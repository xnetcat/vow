const buf = new ArrayBuffer(4);
const view = new Uint8Array(buf);
view[0] = 42;
structuredClone(buf, { transfer: [buf] }); // moves the bytes out of buf
console.log(view[0]);
