// `node vectors.mjs DIRECTORY`: the questions for `tool.vow` that are in files of others, with their answers.
// From `testvectors_v1` of https://github.com/C2SP/wycheproof: the files named below. From
// `gen-val/json-files/ML-KEM-*-FIPS203/internalProjection.json` of https://github.com/usnistgov/ACVP-Server: as
// `keyGen.json` and `encapDecap.json`. A file that is not there is left out.
import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";

const directory = process.argv[2];
const lines = [];
const ask = (answer, ...words) => lines.push(words.map((w) => (w === "" ? "-" : w)).join(" ") + "\t" + (answer === "" ? "-" : answer));
const read = (name, each) => {
  const file = path.join(directory, name);
  if (fs.existsSync(file)) for (const g of JSON.parse(fs.readFileSync(file, "utf8")).testGroups) for (const t of g.tests) each(g, t);
};
const hash = (kind, s) => crypto.createHash("sha" + kind).update(Buffer.from(s, "hex")).digest("hex");
// What is "acceptable" may be taken or refused.
const verdict = (t, words) => { if (t.result !== "acceptable") ask(t.result === "valid" ? "good" : "bad", ...words); };

for (const [name, suites] of [["aes_gcm", { 128: [4865, 14865], 256: [4866, 14866] }], ["chacha20_poly1305", { 256: [4867] }]])
  read(name + "_test.json", (g, t) => {
    if (g.ivSize === 96 && g.tagSize === 128) for (const suite of suites[g.keySize] ?? []) {
      if (t.result === "valid") ask(t.ct + t.tag, "aead-seal", suite, t.key, t.iv, t.aad, t.msg);
      ask(t.result === "valid" ? t.msg : "forged", "aead-open", suite, t.key, t.iv, t.aad, t.ct + t.tag);
    }
  });
for (const kind of [256, 384, 512]) {
  read(`hmac_sha${kind}_test.json`, (g, t) => { if (g.tagSize === kind && t.result === "valid") ask(t.tag, "hmac", kind, t.key, t.msg); });
  read(`hkdf_sha${kind}_test.json`, (g, t) => {
    if (t.result === "valid") ask(t.okm, "hkdf-expand", kind, crypto.createHmac("sha" + kind, Buffer.from(t.salt, "hex")).update(Buffer.from(t.ikm, "hex")).digest("hex"), t.info, t.size);
  });
}
read("x25519_test.json", (g, t) => ask(/^0+$/.test(t.shared) ? "refused" : t.shared, "x25519", t.private, t.public));
read("ed25519_test.json", (g, t) => verdict(t, ["ed-verify", g.publicKey.pk, t.msg, t.sig]));
for (const [bits, name] of [[256, "secp256r1_sha256"], [384, "secp384r1_sha384"]]) {
  read(`ecdsa_${name}_test.json`, (g, t) => verdict(t, ["ecdsa-der", bits, g.publicKey.uncompressed, hash(bits, t.msg), t.sig]));
  read(`ecdsa_${name}_p1363_test.json`, (g, t) => verdict(t, ["ecdsa-verify", bits, g.publicKey.uncompressed, hash(bits, t.msg), t.sig]));
  read(`ecdh_secp${bits}r1_ecpoint_test.json`, (g, t) => {
    const key = t.private.replace(/^0+/, "").padStart(bits / 4, "0");
    // A point that is written shorter is not taken here, TLS 1.3 has none.
    const right = t.result === "valid" && t.public.length === bits / 2 + 2;
    if (t.result !== "acceptable" || !right) ask(right ? t.shared : "refused", "ecdh", bits, key, t.public);
  });
}
for (const [name, what] of [["rsa_pss_2048_sha256_mgf1_32", "pss-verify"], ["rsa_pss_4096_sha512_mgf1_32", "pss-verify"], ["rsa_signature_2048_sha256", "rsa-verify"], ["rsa_signature_3072_sha384", "rsa-verify"], ["rsa_signature_4096_sha512", "rsa-verify"]])
  read(name + "_test.json", (g, t) => {
    const kind = Number(g.sha.slice(4)), n = g.publicKey.modulus.replace(/^00/, "");
    // Here the salt has to be as long as the hash, as TLS wants it.
    if (what === "rsa-verify" || g.sLen === kind / 8) verdict(t, [what, kind, n, g.publicKey.publicExponent, hash(kind, t.msg), t.sig]);
    else ask("bad", what, kind, n, g.publicKey.publicExponent, hash(kind, t.msg), t.sig);
  });
const low = (s) => s.toLowerCase();
read("mlkem_768_keygen_seed_test.json", (g, t) => ask(t.ek + t.dk, "mlkem-keys", t.seed.slice(0, 64), t.seed.slice(64)));
read("mlkem_768_encaps_test.json", (g, t) => ask(t.result === "valid" ? t.K + t.c : "refused", "mlkem-seal", t.ek, t.m));
read("mlkem_768_test.json", (g, t) => { if (t.seed.length === 128) ask(t.result === "valid" ? t.K : "refused", "mlkem-open-seed", t.seed.slice(0, 64), t.seed.slice(64), t.c); });
read("keyGen.json", (g, t) => { if (g.parameterSet === "ML-KEM-768") ask(low(t.ek + t.dk), "mlkem-keys", t.d, t.z); });
read("encapDecap.json", (g, t) => {
  if (g.parameterSet !== "ML-KEM-768") return;
  if (g.function === "encapsulation") ask(low(t.k + t.c), "mlkem-seal", t.ek, t.m);
  if (g.function === "decapsulation") ask(low(t.k), "mlkem-open", t.dk, t.c);
  if (g.function === "encapsulationKeyCheck" && !t.testPassed) ask("refused", "mlkem-seal", t.ek, "00".repeat(32));
});
process.stdout.write(lines.join("\n") + "\n");
