// What a user does in VS Code with the extension in `editors/vscode`, as a program. It uses only
// the API of VS Code, so it runs in the real one too:
//
//   code --extensionDevelopmentPath=$PWD/editors/vscode \
//     --extensionTestsPath=$PWD/crates/cli/tests/vscode/scenario.js DIR
//
// where DIR/.vscode/settings.json says `{ "vow.path": "/path/to/vow" }`. The test suite runs it
// with `mock.js` in the place of VS Code.
'use strict';

const assert = require('assert');
const fs = require('fs');
const path = require('path');
const vscode = require('vscode');

const LIB = `// Where something is.
type lib.Point { at(x: i64, y: i64) }

// é𝕏: how far to the right.
fn lib.right(p: lib.Point) -> i64 { p.x }
`;
const MAIN = `import "lib.vow";

type Shape { dot(p: lib.Point), none }

// 𝕏
fn first(s: Shape) -> i64 {
  match s {
    dot(p) => lib.right(p),
  }
}
`;

async function until(what, get) {
  const end = Date.now() + 30000;
  for (;;) {
    const found = await get();
    if (found) return found;
    assert(Date.now() < end, `no ${what()}`);
    await new Promise((r) => setTimeout(r, 20));
  }
}

exports.run = async () => {
  const dir = vscode.workspace.workspaceFolders[0].uri.fsPath;
  const file = (name) => vscode.Uri.file(path.join(dir, name));
  fs.writeFileSync(file('lib.vow').fsPath, LIB);
  fs.writeFileSync(file('main.vow').fsPath, MAIN);
  const uri = file('main.vow');
  const main = await vscode.workspace.openTextDocument(uri);
  const at = (word, step = 0, d = main) => d.positionAt(d.getText().indexOf(word) + step);
  const run = (command, ...args) => vscode.commands.executeCommand(command, ...args);
  const codes = (u = uri) => vscode.languages.getDiagnostics(u).map((d) => d.code);
  const says = (wanted, u = uri) => until(() => `diagnostics [${wanted}], but [${codes(u)}]`, () => JSON.stringify(codes(u)) === JSON.stringify(wanted));
  const change = async (from, to, u = uri) => {
    const d = await vscode.workspace.openTextDocument(u);
    const start = d.getText().indexOf(from);
    assert(start >= 0, from);
    const edit = new vscode.WorkspaceEdit();
    edit.replace(u, new vscode.Range(d.positionAt(start), d.positionAt(start + from.length)), to);
    assert(await vscode.workspace.applyEdit(edit));
  };

  // A mistake, and what repairs it.
  await says(['E2017']);
  const [said] = vscode.languages.getDiagnostics(uri);
  assert.strictEqual(said.severity, vscode.DiagnosticSeverity.Error);
  assert(said.message.startsWith('missing arm for `none`'), said.message);
  const actions = await run('vscode.executeCodeActionProvider', uri, said.range);
  const action = actions.find((a) => a.title === 'Add the missing arm');
  assert(await vscode.workspace.applyEdit(action.edit));
  assert(main.getText().includes('    dot(p) => lib.right(p),\n    none => ?,\n  }'), main.getText());
  await says(['E2001']);

  // The goal of the hole, a type and a comment of the other file.
  const hover = async (p) => (await run('vscode.executeHoverProvider', uri, p)).flatMap((h) => h.contents).map((c) => c.value).join('\n');
  assert((await hover(at('?'))).includes('goal: i64'));
  assert((await hover(at('(p),', 1))).includes('p: lib.Point'));
  const right = await hover(at('lib.right', 5));
  assert(right.includes('fn lib.right(p: lib.Point) -> i64') && right.includes('é𝕏: how far'), right);
  await change('?', '0');
  await says([]);

  // Places.
  const [place] = await run('vscode.executeDefinitionProvider', uri, at('lib.right', 5));
  const lib = await vscode.workspace.openTextDocument(place.uri || place.targetUri);
  assert.strictEqual(lib.uri.fsPath, file('lib.vow').fsPath);
  assert.strictEqual(lib.getText(place.range || place.targetSelectionRange), 'lib.right');
  assert.strictEqual((await run('vscode.executeReferenceProvider', uri, at('lib.Point', 5))).length, 3);
  const symbols = await run('vscode.executeDocumentSymbolProvider', uri);
  assert.deepStrictEqual(symbols.map((s) => s.name), ['Shape', 'first']);
  assert.deepStrictEqual(symbols[0].children.map((s) => [s.name, s.kind]), [['dot', vscode.SymbolKind.EnumMember], ['none', vscode.SymbolKind.EnumMember]]);
  const everywhere = await run('vscode.executeWorkspaceSymbolProvider', 'right');
  assert(everywhere.some((s) => s.name === 'lib.right' && s.location.uri.fsPath === file('lib.vow').fsPath));

  // While something is written.
  await change('=> 0', '=> { let q = lib.Point.at(1, 2); q. }');
  const found = await run('vscode.executeCompletionItemProvider', uri, at('q. }', 2), '.');
  const fields = found.items.filter((i) => i.kind === vscode.CompletionItemKind.Field).map((i) => i.label);
  assert.deepStrictEqual(fields, ['x', 'y']);
  const help = await run('vscode.executeSignatureHelpProvider', uri, at('2);'), ',');
  assert.strictEqual(help.signatures[0].label, 'at(x: i64, y: i64)');
  assert.strictEqual(help.activeParameter, 1);
  await change('q. }', 'q.y }');
  await says([]);

  // A new name in both files, and one that is refused.
  const renamed = await run('vscode.executeDocumentRenameProvider', uri, at('lib.right', 5), 'lib.east');
  assert.strictEqual(renamed.entries().length, 2);
  assert(await vscode.workspace.applyEdit(renamed));
  assert(main.getText().includes('lib.east(p)') && lib.getText().includes('fn lib.east('));
  await says([]);
  await assert.rejects(async () => run('vscode.executeDocumentRenameProvider', uri, at('first'), 'Shape'));

  // The other file is wrong, on both sides of its characters of two units.
  await change('p.x', 'true', lib.uri);
  await says(['E2002'], lib.uri);
  await change('𝕏: how', '𝕏𝕏: how', lib.uri);
  await says(['E2002'], lib.uri);
  const [there] = vscode.languages.getDiagnostics(lib.uri);
  assert.strictEqual(lib.getText(there.range), 'true');
  await change('true', 'p.x', lib.uri);
  await says([], lib.uri);

  // The formatter and the colours.
  await change('  match s {', 'match   s   {');
  const edits = await run('vscode.executeFormatDocumentProvider', uri, { tabSize: 2, insertSpaces: true });
  const formatted = new vscode.WorkspaceEdit();
  formatted.set(uri, edits);
  assert(await vscode.workspace.applyEdit(formatted));
  assert(main.getText().includes('\n  match s {\n'), main.getText());
  const legend = await run('vscode.provideDocumentSemanticTokensLegend', uri);
  const tokens = await run('vscode.provideDocumentSemanticTokens', uri);
  assert.deepStrictEqual([legend.tokenTypes[tokens.data[3]], tokens.data[2]], ['keyword', 6]);

  // What nobody wrote, and what `vow lint` finds after a file is opened, one by one and all at once.
  const small = file('small.vow');
  fs.writeFileSync(small.fsPath, 'fn twice(n: i64) -> i64 {\n  let unused = n * 3;\n  let m = n + n;\n  m\n}\n\nproc test.twice() -> Bool { twice(2) == 4 }\n');
  const other = await vscode.workspace.openTextDocument(small);
  const whole = new vscode.Range(new vscode.Position(0, 0), new vscode.Position(7, 0));
  const hints = await run('vscode.executeInlayHintProvider', small, whole);
  assert.deepStrictEqual(hints.map((h) => [other.offsetAt(h.position), h.label]), [[38, ': i64'], [55, ': i64']]);
  await says(['unused-variable'], small);
  const [found1] = vscode.languages.getDiagnostics(small);
  assert.strictEqual(found1.severity, vscode.DiagnosticSeverity.Warning);
  const fixes = await run('vscode.executeCodeActionProvider', small, found1.range);
  assert(fixes[0].edit && fixes[0].diagnostics.length === 1, JSON.stringify(fixes));
  const [fixAll] = await run('vscode.executeCodeActionProvider', small, whole, 'source.fixAll.vow');
  assert(await vscode.workspace.applyEdit(fixAll.edit));
  assert(!other.getText().includes('unused'), other.getText());
  await says([], small);
  const [button] = await run('vscode.executeCodeLensProvider', small, 10);
  assert.strictEqual(button.command.title, 'Run test');
  const started = await run(button.command.command, ...button.command.arguments);
  if (started && started.execution) {
    const args = started.execution.args || [];
    assert.deepStrictEqual(args.slice(-4), [small.fsPath, '--filter', 'test.twice', '--exact']);
  }

  // The server dies, and starts again by itself; and it is told to.
  await change('=> {', '=> { let z = true + 1;');
  await until(() => 'an error', () => codes().length > 0);
  const { client } = vscode.extensions.getExtension('xnetcat.vow').exports;
  const before = client.server.process.pid;
  client.server.process.kill('SIGKILL');
  await until(() => 'a new server', () => client.server && client.server.process.pid !== before);
  await until(() => 'its diagnostics', () => codes().length > 0);
  await run('vow.restart');
  await until(() => 'its diagnostics', () => codes().length > 0);
  await change(' let z = true + 1;', '');
  await says([]);
};
