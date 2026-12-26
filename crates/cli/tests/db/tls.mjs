// tls.mjs KIND SERVER DIR: TLS in front of the server at port SERVER, which has none. `postgres` answers the request for TLS first. Writes
// DIR/root.pem, the certificate to trust, and DIR/other.pem, one that has nothing to do with it, and says its port. The certificate of the
// server is for 127.0.0.1 and no other name.
import { writeFileSync } from "node:fs";
import net from "node:net";
import tls from "node:tls";
import { SERVER, ca, certificate, file, names, pair, pem, purposes, usage } from "../crypto/certs.mjs";

const [kind, server, dir] = process.argv.slice(2);
const now = Math.floor(Date.now() / 1000);
const times = { from: now - 86400, to: now + 86400 };
const root = (key) => certificate({ ...times, subject: "Root", issuer: "Root", key, exts: [ca(), usage(6)] });
const [top, own] = [pair("P-256", 1), pair("P-256", 2)];
const leaf = certificate({ ...times, subject: "db", issuer: "Root", key: own, by: top, exts: [names("127.0.0.1"), usage(128), purposes(SERVER)] });
writeFileSync(`${dir}/root.pem`, file(root(top)));
writeFileSync(`${dir}/other.pem`, file(root(pair("P-256", 3))));
const key = pem("PRIVATE KEY", own.privateKey.export({ format: "der", type: "pkcs8" }));

const secure = (raw) => {
  const c = new tls.TLSSocket(raw, { isServer: true, key, cert: file(leaf), minVersion: "TLSv1.3" });
  c.on("error", () => raw.destroy());
  c.on("secure", () => {
    // Small records: an answer comes in many of them, and a message ends in the middle of one.
    c.setMaxSendFragment(512);
    const s = net.connect(Number(server), "127.0.0.1");
    s.on("error", () => c.destroy());
    c.pipe(s).pipe(c);
  });
};
const front = net.createServer((raw) => {
  raw.on("error", () => {});
  if (kind === "postgres") {
    raw.once("readable", () => {
      const asked = raw.read(8);
      if (asked?.toString("hex") !== "0000000804d2162f") return raw.destroy();
      raw.write("S");
      secure(raw);
    });
  } else secure(raw);
});
front.listen(0, "127.0.0.1", () => console.log(front.address().port));
setTimeout(() => process.exit(1), 120000);
