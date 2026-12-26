// node call.mjs MODULE: calls the function of the module, `compute` or Vow's `main`, and prints what it returns.
import { readFileSync } from "node:fs";

const none = () => { throw new Error("the module asks for something from outside"); };
const module = await WebAssembly.compile(readFileSync(process.argv[2]));
const imports = {};
for (const { module: from, name, kind } of WebAssembly.Module.imports(module)) if (kind === "function") (imports[from] ??= {})[name] = none;
const { exports } = await WebAssembly.instantiate(module, imports);
console.log(String((exports.compute ?? exports.main)()));
