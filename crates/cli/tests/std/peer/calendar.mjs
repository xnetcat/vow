// `std/calendar.vow` against the `Date` of Node, which knows the same calendar.
import { finish, pick, random, same } from "./peer.mjs";

const iso = (s, offset) => {
  const t = new Date((s + offset * 60) * 1000).toISOString().replace(".000Z", ""), a = Math.abs(offset), two = (n) => String(n).padStart(2, "0");
  return t + (offset === 0 ? "Z" : `${offset < 0 ? "-" : "+"}${two(Math.floor(a / 60))}:${two(a % 60)}`);
};
const low = Date.UTC(0, 0, 1) - Date.UTC(1900, 0, 1) + new Date("0000-01-01T00:00:00Z").getTime(), high = Date.UTC(9999, 11, 30);
const some = () => Math.floor((low + (random(1 << 30) / (1 << 30)) * (high - low)) / 1000);
const damage = (s) => { const at = random(s.length); return s.slice(0, at) + pick(["", "0", "9", " ", "-", ":", "T", "x", "60", "31"]) + s.slice(at + random(3)); };

// What RFC 3339 allows, by its grammar and the length of the month; the rest is left to `Date`.
function rfc(s) {
  const m = /^(\d{4})-(\d\d)-(\d\d)[Tt ](\d\d):(\d\d):(\d\d)(\.\d+)?([Zz]|([+-])(\d\d):(\d\d))$/.exec(s);
  if (!m || +m[2] < 1 || +m[2] > 12 || +m[4] > 23 || +m[5] > 59 || +m[6] > 60 || +(m[10] ?? 0) > 23 || +(m[11] ?? 0) > 59) return "none";
  const d = new Date(`${m[1]}-${m[2]}-${m[3]}T00:00:00Z`);
  if (isNaN(d) || d.getUTCDate() !== +m[3]) return "none";
  const offset = m[9] ? (m[9] === "-" ? -1 : 1) * (+m[10] * 60 + +m[11]) + 0 : 0, t = d.getTime() / 1000 + +m[4] * 3600 + +m[5] * 60 + +m[6] - offset * 60;
  if (m[6] === "60" && (t % 86400 !== 0 || new Date(t * 1000).getUTCDate() !== 1)) return "none";
  const part = m[6] === "60" ? "" : (m[7] ?? "").slice(0, 10).replace(/0+$/, "").replace(/^\.$/, "");
  const [day, zone] = [iso(t, offset).slice(0, -(offset ? 6 : 1)), iso(t, offset).slice(-(offset ? 6 : 1))];
  return `${day}${part}${zone} ${t} `;
}
const days = ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"], months = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split(" ");
function http(s) {
  const short = days.map((d) => d.slice(0, 3)).join("|"), names = months.join("|"), clock = "(\\d\\d):(\\d\\d):(\\d\\d)";
  let y, mo, d, c, m;
  if ((m = new RegExp(`^(?:${short}), (\\d\\d) (${names}) (\\d{4}) ${clock} GMT$`).exec(s))) [d, mo, y, c] = [m[1], m[2], +m[3], m.slice(4)];
  else if ((m = new RegExp(`^(?:${days.join("|")}), (\\d\\d)-(${names})-(\\d\\d) ${clock} GMT$`).exec(s))) [d, mo, y, c] = [m[1], m[2], +m[3] + (+m[3] > 76 ? 1900 : 2000), m.slice(4)];
  else if ((m = new RegExp(`^(?:${short}) (${names}) ( \\d|\\d\\d) ${clock} (\\d{4})$`).exec(s))) [d, mo, y, c] = [m[2], m[1], +m[6], m.slice(3)];
  else return "none";
  const t = new Date("2000-01-01T00:00:00Z");
  t.setUTCFullYear(y, months.indexOf(mo), +d);
  if (t.getUTCDate() !== +d || +c[0] > 23 || +c[1] > 59 || +c[2] > 60) return "none";
  const all = t.getTime() / 1000 + +c[0] * 3600 + +c[1] * 60 + +c[2];
  return `${iso(all, 0)} ${all} `;
}

for (let i = 0; i < 15_000; i++) {
  const s = some(), offset = random(3) ? random(2879) - 1439 : 0, d = new Date(s * 1000), two = (n) => String(n).padStart(2, "0");
  const safe = Math.min(Math.max(s, low / 1000 + 90000), high / 1000);
  same("show", String(safe), String(offset), `${iso(safe, offset)} ${new Date(safe * 1000).toUTCString()} ${new Date((safe + offset * 60) * 1000).getUTCDay()}`);
  let r = iso(safe, offset);
  if (random(2)) r = r.replace(/(?=[Z+]|-\d\d:\d\d$)/, "." + random(10 ** (1 + random(9))) + pick(["", "0", "000", "12345678901"]));
  if (random(8) === 0) r = r.replace(/T..:..:../, pick(["T23:59:60", "T22:59:60"])).replace(/-\d\dT/, pick(["-31T", "-30T", "-28T"]));
  if (random(3) === 0) r = damage(r);
  same("rfc", r, "", rfc(r));
  const u = d.toUTCString(), old = `${days[d.getUTCDay()]}, ${two(d.getUTCDate())}-${months[d.getUTCMonth()]}-${u.slice(14, 16)} ${u.slice(17)}`;
  let h = pick([u, old, `${u.slice(0, 3)} ${u.slice(8, 11)} ${String(d.getUTCDate()).padStart(2)} ${u.slice(17, 25)} ${u.slice(12, 16)}`]);
  if (random(3) === 0) h = damage(h);
  same("http", h, "", http(h));
  // The first of the month, some months later, and the same day in it or the last one.
  const day = Math.floor(safe / 86400), n = random(600) - 300, a = new Date(day * 86400000), b = new Date(0), last = new Date(0);
  b.setUTCFullYear(a.getUTCFullYear(), a.getUTCMonth() + n, 1);
  last.setUTCFullYear(a.getUTCFullYear(), a.getUTCMonth() + n + 1, 0);
  b.setUTCDate(Math.min(a.getUTCDate(), last.getUTCDate()));
  if (b.getUTCFullYear() >= 0 && b.getUTCFullYear() < 10000) same("months", String(day), String(n), b.toISOString().slice(0, 10));
}
finish();
