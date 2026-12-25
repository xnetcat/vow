// `std/semver.vow` against the regular expression that semver.org gives, and the order of section 11 of the specification.
import { finish, pick, random, same } from "./peer.mjs";

const form = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)(?:-((?:0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*)(?:\.(?:0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*))*))?(?:\+([0-9a-zA-Z-]+(?:\.[0-9a-zA-Z-]+)*))?$/;
const small = (m) => m && m.slice(1, 4).every((n) => BigInt(n) < 1n << 63n);
const sign = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
function order(a, b) {
  for (let i = 1; i < 4; i++) if (a[i] !== b[i]) return sign(BigInt(a[i]), BigInt(b[i]));
  if (!a[4] || !b[4]) return sign(a[4] ? 0 : 1, b[4] ? 0 : 1);
  const x = a[4].split("."), y = b[4].split(".");
  for (let i = 0; i < x.length && i < y.length; i++) {
    const p = /^\d+$/.test(x[i]), q = /^\d+$/.test(y[i]);
    const r = p && q ? sign(BigInt(x[i]), BigInt(y[i])) : p !== q ? (p ? -1 : 1) : sign(x[i], y[i]);
    if (r) return r;
  }
  return sign(x.length, y.length);
}
const word = () => Array.from({ length: 1 + random(3) }, () => pick(["0", "1", "10", "9", "a", "B", "-", "Z"])).join("");
const words = () => Array.from({ length: 1 + random(3) }, word).join(".");
const number = () => pick(["0", "1", "2", "10", "9", "11", "9223372036854775807", "9223372036854775808", "0", "1", "1"]);
const some = () => [number(), pick(["0", "1"]), pick(["0", "1"])].join(".") + (random(3) ? "-" + words() : "") + (random(3) ? "" : "+" + words());

for (let i = 0; i < 30_000; i++) {
  let a = some(), b = some();
  if (random(3) === 0) { const at = random(a.length + 1); a = a.slice(0, at) + pick(["", ".", "-", "+", "0", " ", "_", "é", "x"]) + a.slice(at + random(2)); }
  const x = form.exec(a), y = form.exec(b);
  same("one", a, "", small(x) ? `${a} ${x[4] ?? ""} ${x[5] ?? ""}` : "none");
  if (small(x) && small(y)) same("two", a, b, String(order(x, y)));
}
// Ranges: what node-semver 7.8.6 (npm) and the crate semver 1.0.28 (cargo) say of a version. A sample of 59,418 cases that were compared with both.
const said = `
npm|1.2.3|~1.x.3|in
npm|1.9.0|~1.x.3|in
npm|2.0.0|~1.x.3|out
npm|1.2.3|1.x.3|in
npm|1.9.0|1.x.3|in
npm|2.0.0|1.x.3|out
npm|1.2.3|x.2.3|in
npm|1.9.0|x.2.3|in
npm|2.0.0|x.2.3|in
npm|1.2.3|^=1.2|in
npm|1.9.0|^=1.2|in
npm|2.0.0|^=1.2|out
npm|1.2.3|^=1.2.3|in
npm|1.9.0|^=1.2.3|in
npm|2.0.0|^=1.2.3|out
npm|1.2.3|~=v1.2.3|in
npm|1.9.0|~=v1.2.3|out
npm|2.0.0|~=v1.2.3|out
npm|1.2.3|==1.2|in
npm|1.9.0|==1.2|out
npm|2.0.0|==1.2|out
npm|1.2.3|==1.2.3|none
npm|1.9.0|==1.2.3|none
npm|2.0.0|==1.2.3|none
npm|1.2.3|=v1.2.3|in
npm|1.9.0|=v1.2.3|out
npm|2.0.0|=v1.2.3|out
npm|1.2.3|= v1.2.3|in
npm|1.9.0|= v1.2.3|out
npm|2.0.0|= v1.2.3|out
npm|1.2.3|v=1.2|in
npm|1.9.0|v=1.2|out
npm|2.0.0|v=1.2|out
npm|1.2.3|v=1.2.3|none
npm|1.9.0|v=1.2.3|none
npm|2.0.0|v=1.2.3|none
npm|1.2.3|^ = 1.2|in
npm|1.9.0|^ = 1.2|in
npm|2.0.0|^ = 1.2|out
npm|1.2.3|^= v1.2|in
npm|1.9.0|^= v1.2|in
npm|2.0.0|^= v1.2|out
npm|1.2.3|~>= 1|in
npm|1.9.0|~>= 1|in
npm|2.0.0|~>= 1|out
npm|1.2.3|~> = 1|none
npm|1.9.0|~> = 1|none
npm|2.0.0|~> = 1|none
npm|1.2.3|>==1.2|in
npm|1.9.0|>==1.2|in
npm|2.0.0|>==1.2|in
npm|1.2.3|>==1.2.3|none
npm|1.9.0|>==1.2.3|none
npm|2.0.0|>==1.2.3|none
npm|1.2.3|>= =1.2|in
npm|1.9.0|>= =1.2|in
npm|2.0.0|>= =1.2|in
npm|1.2.3|v 1.2|none
npm|1.9.0|v 1.2|none
npm|2.0.0|v 1.2|none
npm|1.2.3|^vv1.2.3|in
npm|1.9.0|^vv1.2.3|in
npm|2.0.0|^vv1.2.3|out
npm|1.2.3|1.0 - = 2|in
npm|1.9.0|1.0 - = 2|in
npm|2.0.0|1.0 - = 2|in
npm|1.2.3|1.0 - =2|in
npm|1.9.0|1.0 - =2|in
npm|2.0.0|1.0 - =2|in
npm|1.2.3|1.0.0 - =2.0.0|none
npm|1.9.0|1.0.0 - =2.0.0|none
npm|2.0.0|1.0.0 - =2.0.0|none
npm|1.2.3|>1.x.3 <=2.*.1|out
npm|1.9.0|>1.x.3 <=2.*.1|out
npm|2.0.0|>1.x.3 <=2.*.1|in
npm|1.2.3|0.x.x-a|out
npm|1.9.0|0.x.x-a|out
npm|2.0.0|0.x.x-a|out
npm|1.0.0| 2.3.1-a.1 ~ 2.X || <= 1.x.x|in
npm|10.2.2-a.1|~10.2.2-1|in
npm|0.0.1|* - 0.0.1|in
npm|10.0.3|>1.2.0-0+b.1|in
npm|1.0.0|~x =1.x|in
npm|0.0.0|<=0.*.x  ~vx|in
npm|1.0.0| 1.X.* <10|in
npm|0.0.1|^ *||~ 0||0.0.10-a.1 - 1.X|in
npm|2.2.0|>=2.1.x|in
npm|1.10.0+b.1|> 1.2.X||=3.0.3-rc.1.z ~0.2.x|in
npm|0.0.0|^ 0.X ~0.*.*|in
npm|1.0.0|~* ~> * ^x||<=1.*.x|in
npm|1.10.0|<=1.10|in
npm|10.1.0|=10.1.0|in
npm|10.1.1|<=v10.2.1|in
npm|0.0.0|^ x  ~ 0.X|in
npm|9.0.0|1.1.3-rc.1.z - 10.*.X|in
npm|0.1.0|x 0|in
npm|0.0.1-rc.1.z|^0.0.1-rc.1.z >=0.x.*|in
npm|0.0.0|=0.*.x|in
npm|0.3.10-1|0.0.* - 0.3.10-rc.1.z|in
npm|10.1.0|~10.X.* ^X|in
npm|3.3.1|0.0.X - 3.3.x|in
npm|10.10.0|<=v10.10  *  >= x|in
npm|0.0.0|>= 0.0.0|in
npm|4.10.0|~vX  >=v3.10.0|in
npm|0.0.0|=v0|in
npm|10.10.0|10.10 || 0.X.X ~>X 1.X|in
npm|0.0.1|0.0.1|in
npm|0.1.0|~>v0|in
npm|0.1.2-a.1|^0.1.2-a.1|in
npm|1.1.1|>=1.1.1|in
npm|10.1.0|>0 ~> vX|in
npm|3.1.0|3.1|in
npm|10.1.0|0.3||~> 10.X|in
npm|1.3.0|~>v10 <2.10||=*||>=1.0 >=1.0.x|in
npm|1.2.1|~ 1.2.1  >0.X.X|in
npm|1.2.2|<= 3.x.*|in
npm|0.0.2|0.X <= 3.0.1|in
npm|3.10.1-rc.1.z|~0.X ||  3.10.1-rc.1.z|in
npm|0.10.10|=0.10|in
npm|1.1.1|>=vX|in
npm|1.10.0|<=10.3|in
npm|1.10.1|x - 1.10.1|in
npm|0.1.1|~0.1.X  *|in
npm|10.10.0|^ 10.2.0|in
npm|1.1.0|1.*.X - 2.2.x|in
npm|1.0.0|~>1 ^1.x.x|in
npm|0.0.0|0 - 0.*.X|in
npm|1.1.0|^vx   1.x  >= x|in
npm|0.2.0|^* 0.2.x|in
npm|2.1.0|^v2.1 || < 1.10 ~v2.*.x|in
npm|1.0.1|0.*.* - X|in
npm|1.0.3|vx 1.* ^*|in
npm|3.1.0|1.0 - 3.*.x || =1.X.x 1.10|in
npm|3.10.2|3.10.2 - 10.1.0-beta.2|in
npm|900719925474099.1.0|^ 900719925474099.0.0|in
npm|0.1.0|0.X || =0.10 <=1.0 ~0.*|in
npm|10.1.0|x *|in
npm|2.0.0|~2.*.x||>1.0.10|in
npm|0.1.1-rc.1.z|0.1.1-rc.1.z - 0.X|in
npm|3.0.0|3.X|in
npm|3.1.0|= 3.1|in
npm|3.1.0|1.0.X - 10.2|in
npm|1.1.2|~v1.1.2-beta.2|in
npm|2.0.0|=v2.x.*|in
npm|2.1.0|~>2.1|in
npm|0.0.0|0.* - 1.X.x|in
npm|0.0.0|^ v0 ^ *|in
npm|0.3.0|0.3.*|in
npm|2.0.0|< 10.1.10  ^ v2|in
npm|1.0.0|1.1 - 0.2.0||1.x - 3.1.1-rc.1.z|in
npm|1.0.0|>v0||~>0.0.1-a.1 >=1.* ~1|in
npm|0.0.0|<= 10.1.x ~ * >v3.1.1 || 0.0.X|in
npm|1.2.10|>= 0.2.10||3.0||10 - 10.*.x|in
npm|0.0.0|2.2 - 0||3.0.x  3.0||^X|in
npm|1.0.0|^ 1.0|in
npm|2.2.1|^ 2.1.1|in
npm|0.0.0|<= 1.0  0.*.X|in
npm|0.0.0|<=0.* ~v0.X||~ x|in
npm|3.0.0|=v3|in
npm|10.0.0|^ 10.X.X|in
npm|0.0.0|~>0.0.0|in
npm|0.2.1|^0.2.X 0.x.x ~*|in
npm|0.0.0|<=0.0|in
npm|2.10.3-a.1|X - 2.10.3-beta.2|in
npm|1.0.0|~ 1|in
npm|2.10.1|<=2.10.1 || <3.3.X|in
npm|3.0.0|^3 vx|in
npm|0.0.0|^ v0 ~>10||<2|in
npm|11.0.0|^10.*  ^2.X|out
npm|10.0.0|>10.* ~>10 = 1|out
npm|1.1.0-rc.1.z|^2.1.0-rc.1.z|out
npm|10.1.0-1|<10.*|out
npm|0.1.2|1.1.0-a - 0.2.2|out
npm|2.0.0|2.0.* ~2.3.X|out
npm|0.0.0|^0.0 > 0.0.X >3.1.3|out
npm|3.0.0|<=2.X ^3|out
npm|2.1.0|>2.1.0+b.1|out
npm|0.2.0|~>0.2 >=1.1.1|out
npm|10.2.1|<=0.x.X ^10|out
npm|9.1.0-beta.2|^x 10.1.*|out
npm|1.0.0-rc.1.z|^0.* || 0.0.x - 0.*.X|out
npm|1.0.0-beta.2|~>900719925474099.0.0 v1.0|out
npm|1.0.0-a.1|~2.10.0+b.1|out
npm|1.0.0-a.1|>1.0.x  ~0.3 || 1.x - *|out
npm|3.0.1|>2.10.x  10.1.x < 3.0.1|out
npm|0.3.10|<=1.x > 0.X.x|out
npm|2.0.0-0|>=2.*.X  0.x|out
npm|10.11.0-beta.2|~10.10|out
npm|0.1.3|X  >X|out
npm|0.3.3|10 - 3.0|out
npm|1.0.1-0|<1.0.1-1 <1.*|out
npm|1.10.0+b.1|~>10.0.0|out
npm|1.0.0-a|^ v1|out
npm|10.1.0-1|^3.x < X|out
npm|1.3.2-1|=10.1.0  <v2.*|out
npm|0.11.3|1.x - 0.10.3|out
npm|1.10.0-a|> v2|out
npm|0.1.0-0|0.1.0-a.1 - 3.10|out
npm|3.1.3|~>x >X <= 1.X.*|out
npm|2.3.3|>x  >=1.X.*  ~v1.3.3|out
npm|3.0.0|~> 3.3.*  =10.X|out
npm|1.1.1-a|>3.X.x|out
npm|2.2.0|>=3.2|out
npm|2.1.10-beta.2|0 ~v1.x.x >=v1.1.10-beta.2|out
npm|0.2.1|~ v1.10.3-0 1.X ~>0.2.1|out
npm|2.0.0|v2.2 ~2|out
npm|0.1.0| 2.3.0 >v0.3.2|out
npm|9.1.0-0|<=10.1.X ~ 3.x|out
npm|2.10.2-beta.2|2.3.3|out
npm|2.2.2|^0.10 ~2.3.2|out
npm|2.3.2-a.1|3.2 - 2.3.2|out
npm|1.2.1|~> 0.3|out
npm|0.0.0-beta.2|2.*.X <0.*  3.3.X|out
npm|0.0.1|^ 900719925474099.0.0 ~1.0.X|out
npm|2.0.0-beta.2|~3  ~0.*|out
npm|2.1.1-rc.1.z|< 1.0.2-0 ^2.0.0-rc.1.z|out
npm|2.0.0-0|>=v2.X  =1.10  <=0.*|out
npm|1.0.0-1|~>1.X || ~> 2.1.3 ~ 1.0.0|out
npm|1.0.0|<= 0.0.10-rc.1.z+b.1|out
npm|2.0.2|^ v10.X.*  ^2.1.2  = 0.0|out
npm|1.1.0|0.1.* < 1.x|out
npm|1.0.0-beta.2|1 - 10|out
npm|1.1.3-1|^10.1.0 ~>vx v1.1.3-1|out
npm|0.0.0|~* ~v0.* >=v1.*|out
npm|10.0.1-a.1|~ 0.0.2||10 * <v10.1.*|out
npm|3.0.0|^v2.1.2-0+b.1 =v3.x.*|out
npm|3.2.1|<=0.0 > 10|out
npm|0.1.1-rc.1.z|* - 0.1.1|out
npm|2.3.0-a.1|~1.3.0-a.1+b.1  ~ 3.0.0  <v2.0.*|out
npm|0.1.1-0|~>x >=v0.1|out
npm|0.0.1-a.1|~ v3.* >=0.x|out
npm|10.0.0-beta.2|~3.10.3+b.1 <v10|out
npm|0.10.3-beta.2|=0.10.3 ~ 1.3.0 2.1.0-0|out
npm|0.1.0|10.0.x - 0.1.0-a|out
npm|10.3.0|10.3.x - 3.X|out
npm|3.3.1-1| 3.3.1  <=0.3|out
npm|1.2.2-rc.1.z|1.1.2-rc.1.z - 1.X.*|out
npm|0.10.1-beta.2+b.1|<= 2.x.x|out
npm|3.3.0-a|<=1.2.0 || <= 01.2|none
npm|0.1.0|^1.x.x 1.2.3- ~ v1.2.3.4|none
npm|0.0.0|^0.2.2-beta.2||> * >||x - 0.X|none
npm|1.1.0-rc.1.z|<=- v3.X.x|none
npm|1.2.0-a|~2.0 <1.2-a|none
npm|1.3.0-0|0.*.* >= 9007199254740992 ~>1.3.x|none
npm|3.0.0|0.x  >10.1  < 3 || =v3 ~1.2-a|none
npm|2.0.0-a.1|~>v2.1-|none
npm|1.3.10|~v1.2.3- ^0.3.x|none
npm|9007199254740991.0.0-a|^1.x v9007199254740992|none
npm|1.0.0-beta.2|<|=1.0 1.0.X|none
npm|0.0.0-0|<0.X.* ~>3 ~ 9007199254740992|none
npm|0.0.0|2.1.* ^0 1.2-a|none
npm|0.1.10|~v1.2.3.4  0.1.10-beta.2|none
npm|10.0.0-1|^0.X.X  <=0.1.X , ~ 10.*|none
npm|2.0.3|>3.10.1||none
npm|3.0.0|2.0 - 1.2.3.4|none
npm|1.3.0|10.*.* - 01.2|none
npm|10.1.10|10.1.10 || 10.x 01.2 ^0.3.*|none
npm|1.0.0|=v10||2.x - 1.2-a|none
npm|2.0.2|>x x~v1.0.2 ^2.X.X|none
npm|2.0.0|2.*.* - 1.2.3-|none
npm|0.1.1-beta.2|>=0.1.1-beta.2 ^1.2.3.4|none
npm|1.2.3-1|^ 1.*.X <= 0.0.x ~>1.2.3-|none
npm|10.0.0-a|>10.0.0||<=1.3||^v01.2 v0.X ~> v|none
npm|1.0.0|>v10.0.X ~-1.*|none
npm|1.3.3-beta.2|= 1.2.3.4  ^0.1.10-a|none
npm|10.0.0|~>10.* >=9x007199254740992|none
npm|3.1.0-a.1|<1.*  ~0.1<.X  >= 3.X|none
npm|10.0.0-a.1|01.2 - 10.X.X|none
cargo|0.4.0|> 0.3|in
cargo|3.0.0|>=3.X.X|in
cargo|2.0.0|<2.1|in
cargo|3.1.10-rc.1.z| 3.1.10-a|in
cargo|3.0.0|^ 3.*|in
cargo|10.0.2|~ 10.0.2-rc.1.z|in
cargo|1.1.0|> 0.1.0,>=1.X|in
cargo|1.0.0|> 0.0.3+b.1|in
cargo|0.0.0-beta.2|=0.0.0-beta.2|in
cargo|0.2.0|< 1.0.X, ^0|in
cargo|0.1.3|0.1.3-0|in
cargo|10.0.0|^ 10.x|in
cargo|2.2.1|>= 0.10.3|in
cargo|3.1.0|<=3.x.X|in
cargo|0.0.1-a.1|~ 0.0.1-a.1|in
cargo|1.2.0|1.2.*|in
cargo|1.2.0|<= 1.2.X|in
cargo|3.0.0|> 1, 3.x|in
cargo|1.3.0|= 1.3.x|in
cargo|3.3.0|~ 3.3.0|in
cargo|0.0.10|< 0.1.0|in
cargo|1.0.1|~1.0.0,<=1.2.x,~1.0.1|in
cargo|0.10.0|^0.10.*|in
cargo|10.1.1|>=1.0.*|in
cargo|0.1.1-rc.1.z|~ 0.1.1-1|in
cargo|900719925474099.0.0|<= 900719925474099.0.0|in
cargo|0.1.2-0|= 0.1.2-0|in
cargo|3.2.0|>= 3.2.*|in
cargo|1.1.1+b.1|<=1.1|in
cargo|1.0.0|<=1.3.10-a,< 10.*.*,= 1.0.x|in
cargo|2.0.0|2.X.*|in
cargo|2.0.0|~2.X.*|in
cargo|0.10.0|^ 0.10.0|in
cargo|1.1.1|1.1.X|in
cargo|10.0.10|<=10.0.10|in
cargo|3.2.1|^3.2.x|in
cargo|1.0.1|^ 1.0.1|in
cargo|10.3.10|~10.3.10|in
cargo|2.0.3|>=2.0.3|in
cargo|3.0.3|>= 2.10.*|in
cargo|3.3.10|<=10.*.X|in
cargo|0.3.10|<1.3.10, <1.*|in
cargo|0.10.0|^ 0.10|in
cargo|0.3.0| 0.3.X|in
cargo|1.10.10-beta.2|>=1.10.10-1|in
cargo|3.10.10-0|3.10.10-0|in
cargo|10.1.0|^10.1.X|in
cargo|1.0.0|>=1.X.x|in
cargo|0.2.0|~0.2.*|in
cargo|2.0.0|<= 3|in
cargo|0.11.0|>=0.10|in
cargo|11.0.0|>10.0.x|in
cargo|0.3.0|=0.3.0|in
cargo|0.0.0|<0.0.1|in
cargo|3.10.2|>=3.1.0|in
cargo|1.3.0|1.3.0-beta.2|in
cargo|2.0.1|2.0.1|in
cargo|0.0.0|^0.x.x|in
cargo|1.0.3|>0.X.*|in
cargo|10.1.2| 10.1.1|in
cargo|0.3.0|=0.3.*|in
cargo|10.3.0|^ 10.3.X|in
cargo|2.0.1|>= 1.0.10-a.1|in
cargo|2.1.0|>1.1.x,<10.0.0-0|in
cargo|3.0.0|>1.*, 3.*|in
cargo|1.10.0| 1.10.x|in
cargo|0.1.3-0|^0.1.3-0|in
cargo|3.0.10|>= 2.0.10-1|in
cargo|10.0.10|>=1.0.1-rc.1.z|in
cargo|1.0.3|<1.3.2|in
cargo|2.2.2|^2.2.1|in
cargo|1.1.0|^1.X.*|in
cargo|10.1.0|<= 10.x.x|in
cargo|3.1.0|=3.*.*|in
cargo|9.0.0|<=10.0.0|in
cargo|10.3.1-1|= 10.3.1-1|in
cargo|1.0.1|^ 1.*|in
cargo|0.3.1|0.3.*|in
cargo|0.10.10|0.10.10|in
cargo|0.0.0|0.X.X|in
cargo|1.0.0|<=1.X.*|in
cargo|10.0.1|~ 10.0.1|in
cargo|3.3.2|~ 3.3.2-beta.2|in
cargo|1.1.3|<= 1.1.3|in
cargo|0.0.0|0.x.X|in
cargo|3.1.3|3.*.*, < 10.1.3|in
cargo|1.0.1|~1.*|in
cargo|10.1.3|^10.0.3|in
cargo|1.0.0|~1.0.0|in
cargo|2.10.3|^2.10.3|in
cargo|2.0.0-a| 2.0.*|out
cargo|0.0.1|>=0,>=0.1.X,900719925474099.0.0|out
cargo|1.0.3-0|^2.1.10|out
cargo|2.1.0-rc.1.z|>=2.1.X|out
cargo|1.0.0| 1.0,  0.*, ^2.10.*|out
cargo|0.0.10|~0.10.x|out
cargo|1.0.0|<2.1.2, =0.0.*|out
cargo|0.0.1-a|>1.1.*|out
cargo|0.10.0-a.1|<=0.10.X|out
cargo|1.2.0|=3.10.0|out
cargo|3.0.0|>2.*, <=1.0.3-1|out
cargo|1.0.0|=0|out
cargo|3.3.0| 3.1.0-rc.1.z, = 0.x.*|out
cargo|0.1.3-a.1|~0.1.3-beta.2|out
cargo|10.1.0-0|<= 10.0|out
cargo|0.0.0|=0.10,< 0.X.*|out
cargo|10.1.0|< 10.1|out
cargo|3.0.0|^ 10.10.*|out
cargo|9.0.0| 10.X|out
cargo|0.1.0-1|=0.2.0|out
cargo|3.0.2+b.1|0.3.0, ^10.0.10-a.1|out
cargo|3.10.0-a.1|= 1.1.x|out
cargo|1.10.3-a|<1.10.3|out
cargo|1.0.10|^ 3.10.*|out
cargo|3.0.0|=1.1.X, 0.0.10, ~3.*|out
cargo|1.2.10-0|10.10.X|out
cargo|3.0.1-beta.2|~3.0.0-1|out
cargo|3.1.3-0|<2.1.3|out
cargo|2.1.0-a.1|2.X.*|out
cargo|0.10.2+b.1| 2.10|out
cargo|10.0.0|=3,^10|out
cargo|0.3.0|^2.3.10-1|out
cargo|1.0.0| 1.*.x, >10.1.0-1+b.1, <=1.0|out
cargo|1.0.0|^ 1.1.x,^2.0.0|out
cargo|1.0.0|>0.x.*, > 1.x.X, <2.*.x|out
cargo|0.0.0|1.X, ^10.*.*|out
cargo|1.1.2-a.1|1.1.3-beta.2|out
cargo|11.1.0|<=10.1|out
cargo|0.1.0|=0.1.1, >0.x.x, ~0.0|out
cargo|10.10.0-beta.2|>10.10.*|out
cargo|10.0.3+b.1|<0.0.10+b.1|out
cargo|1.3.1|^ 0.3.1+b.1, 1, >= 0.3.1|out
cargo|1.10.0-1|1.10.*|out
cargo|10.0.0|<=1.0.10, ~ 10.X.x|out
cargo|0.10.0-beta.2| 3.*.*|out
cargo|1.2.0-a.1|> 1.2.0-a.1|out
cargo|3.2.1|^0.x,~ 1.10|out
cargo|10.2.0|~3.3, >=10.2.x|out
cargo|0.1.10|< 0.0.*, 3.0.0,>1.x|out
cargo|10.0.0|~10,^1.0.3-a.1|out
cargo|1.4.0|~1.3|out
cargo|4.3.0|<=0.0.0, <=2.1.1, >=3.3|out
cargo|1.0.0|>1.X.X|out
cargo|3.2.1-a|= 0.3.x|out
cargo|4.3.0|~3.0.0, =3.3|out
cargo|2.0.10-a.1|<2.0.10|out
cargo|2.0.0-rc.1.z|^ 2.1.*|out
cargo|0.10.0|~1.0.X|out
cargo|1.1.3-a|3.0.10|out
cargo|1.10.0|>=1.10.0,0.0.2|out
cargo|1.2.1|^ 2.0.x, ~0.X, =1.3.1|out
cargo|2.0.10-0|~2.0.10-rc.1.z|out
cargo|3.0.0-a.1|<2.0.x|out
cargo|0.0.0-0|>=0.X.X|out
cargo|2.10.3-a|=10.1.0-rc.1.z|out
cargo|3.1.0-beta.2|3.1.1-beta.2+b.1|out
cargo|0.10.3-a|^ 0.1.2-a|out
cargo|2.0.0|^1.2, ^ 1.0|out
cargo|2.0.2|^1.1.10-a.1|out
cargo|0.0.3|0.2,<1.0.1|out
cargo|0.0.2|>0.1.0,~> 10.1.1|none
cargo|0.0.0|^ 2.X.0|none
cargo|0.1.2|~3.*.1|none
cargo|3.0.0|>3.*.3|none
cargo|0.0.1|~>0.0.1|none
cargo|1.2.3|<= 1.2.3-,1.X.1|none
cargo|1.1.10|=0.1.10-beta.2, <= 10.*.1|none
cargo|1.0.0-a|^ 1.x.2|none
cargo|10.0.1|>= 2.x.0|none
cargo|10.1.0|>2.1.3,>|none
cargo|0.0.1| 3.1,0.X.2,= 0.x.*|none
cargo|1.0.0|>= 0,~>10.X.0|none
cargo|3.1.1|<, <=1.2.3-, <3.1.1|none
cargo|3.0.0|<1.*.3|none
cargo|10.0.0|~>10.*.2|none
cargo|0.2.1|^ 10.x.3|none
cargo|2.1.0|^1.1.0, ~>1.1|none
cargo|2.0.1|~>10,2.1.1|none
cargo|1.10.1-a|~> 1.10.1|none
cargo|1.0.0|> 1.*.0|none
cargo|10.3.3-a|~> 10.3.2+b.1|none
cargo|10.0.0|~> 3.*.10|none
cargo|2.0.0|^ 2, >0.X.2|none
cargo|0.1.0|^1.X.0|none
cargo|0.0.0|~> 0.*.X|none
cargo|3.0.0-beta.2|>3.*.10|none
cargo|0.2.3|~> 0.2.3+b.1|none
cargo|1.0.0|~> 3,>1|none
cargo|0.2.10|~3.x.0,> 0.3.*|none
cargo|2.3.0|=,~900719925474099.0.0,~>0.X.x|none`;
for (const line of said.trim().split("\n")) {
  const parts = line.split("|");
  same(parts[0], parts[1], parts.slice(2, -1).join("|"), parts.at(-1));
}
for (const range of ["^", "1.2.3.4", ">=1.2 <", "1,2", "a", "1 -2", ">1 | <2", "^-1", "1 - 2 - 3"]) same("npm", "1.2.3", range, "none");
for (const range of ["", "^1 ^2", "1.2.3,", ",1", "1 || 2", "v1", "~>1"]) same("cargo", "1.2.3", range, "none");
finish();
