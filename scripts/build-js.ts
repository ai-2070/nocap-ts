// Builds what Node runs, into `build/`: the command line as one file, and the
// modules that programs import. Node does not read TypeScript in packages. The
// verifier still reads the `.ts` files, so the code of a verified module must
// come out as it went in: types are taken off and nothing else is changed.
import { Glob } from "bun";
import { rm } from "node:fs/promises";

await rm("build", { recursive: true, force: true });

const bundle = await Bun.build({ entrypoints: ["src/main.ts"], target: "node" });
if (!bundle.success) throw new AggregateError(bundle.logs, "the command line does not build");
const text = await bundle.outputs[0]!.text();
// The first lines are for Bun: how to start the file, and that it needs no transpiling.
await Bun.write("build/nocap-ts.js", `#!/usr/bin/env node\n${text.replace(/^#!.*\n/, "").replace(/^\/\/ @bun.*\n/, "")}`);

const strip = new Bun.Transpiler({ loader: "ts", target: "node", minifyWhitespace: false, inline: false, deadCodeElimination: false });
for (const path of [...new Glob("{lib,prelude,effects}/**/*.ts").scanSync(".")].sort()) {
  const code = strip.transformSync(await Bun.file(path).text());
  await Bun.write(`build/${path.replace(/\.ts$/, ".js")}`, code.replace(/(from\s*"\.[^"]*)\.ts"/g, '$1.js"'));
}
