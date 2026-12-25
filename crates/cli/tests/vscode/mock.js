// The part of the API of VS Code that the extension and `scenario.js` use, so that the test suite
// can run them. usage: node mock.js VOW DIR
'use strict';

const fs = require('fs');
const Module = require('module');
const path = require('path');
const url = require('url');

const [vow, dir] = process.argv.slice(2);

class Position {
  constructor(line, character) {
    if (!(line >= 0 && character >= 0)) throw new Error(`no position: ${line}, ${character}`);
    Object.assign(this, { line, character });
  }
  compare(o) {
    return this.line - o.line || this.character - o.character;
  }
}
class Range {
  constructor(start, end) {
    if (!(start instanceof Position && end instanceof Position)) throw new Error('no positions');
    Object.assign(this, { start, end });
  }
  intersection(o) {
    const start = this.start.compare(o.start) > 0 ? this.start : o.start;
    const end = this.end.compare(o.end) < 0 ? this.end : o.end;
    return start.compare(end) > 0 ? undefined : new Range(start, end);
  }
}
class Uri {
  constructor(fsPath) {
    this.fsPath = fsPath;
    this.scheme = 'file';
  }
  static file(p) {
    return new Uri(p);
  }
  static parse(text) {
    return new Uri(url.fileURLToPath(text));
  }
  toString() {
    return url.pathToFileURL(this.fsPath).href;
  }
}
/** A class whose constructor keeps its arguments under these names. */
const record = (...names) =>
  class {
    constructor(...args) {
      names.forEach((n, i) => (this[n] = args[i]));
    }
  };
class WorkspaceEdit {
  constructor() {
    this.files = new Map();
  }
  set(uri, edits) {
    this.files.set(uri.toString(), [uri, edits]);
  }
  replace(uri, range, newText) {
    this.set(uri, [{ range, newText }]);
  }
  entries() {
    return [...this.files.values()];
  }
}

const events = {};
/** An event: called with a listener it adds it. `events[name](x)` tells all. */
const event = (name) => {
  const all = new Set();
  events[name] = (x) => all.forEach((l) => l(x));
  return (listener) => {
    all.add(listener);
    return { dispose: () => all.delete(listener) };
  };
};

class Document {
  constructor(uri) {
    this.uri = uri;
    this.text = fs.readFileSync(uri.fsPath, 'utf8');
    this.version = 1;
    this.languageId = 'vow';
  }
  getText(r) {
    return r ? this.text.slice(this.offsetAt(r.start), this.offsetAt(r.end)) : this.text;
  }
  positionAt(offset) {
    const lines = this.text.slice(0, offset).split('\n');
    return new Position(lines.length - 1, lines[lines.length - 1].length);
  }
  offsetAt(p) {
    const lines = this.text.split('\n');
    return lines.slice(0, p.line).reduce((n, l) => n + l.length + 1, 0) + Math.min(p.character, lines[p.line].length);
  }
}

const providers = {};
const commands = {};
const said = new Map();
const documents = [];
const never = { onCancellationRequested: () => ({ dispose() {} }) };
const register = (name) => (...args) => {
  providers[name] = args;
  return { dispose: () => delete providers[name] };
};
const opened = (uri) => documents.find((d) => d.uri.toString() === uri.toString());
// Asks a provider about the document at `uri`, as VS Code does when there is one.
const about = (name, method) => async (uri, ...args) => providers[name] && providers[name].find((p) => p[method])[method](opened(uri), ...args, never);

const vscode = {
  Position,
  Range,
  Uri,
  WorkspaceEdit,
  Location: record('uri', 'range'),
  TextEdit: record('range', 'newText'),
  MarkdownString: record('value'),
  Hover: class {
    constructor(contents, range) {
      Object.assign(this, { contents: [contents], range });
    }
  },
  DocumentSymbol: record('name', 'detail', 'kind', 'range', 'selectionRange'),
  SymbolInformation: record('name', 'kind', 'containerName', 'location'),
  Diagnostic: record('range', 'message', 'severity'),
  CompletionItem: record('label', 'kind'),
  SignatureHelp: record(),
  SignatureInformation: record('label', 'documentation'),
  ParameterInformation: record('label'),
  SemanticTokens: record('data'),
  SemanticTokensLegend: record('tokenTypes', 'tokenModifiers'),
  CodeAction: record('title', 'kind'),
  CodeActionKind: { QuickFix: 'quickfix', SourceFixAll: { append: (part) => ({ value: `source.fixAll.${part}` }) } },
  InlayHint: record('position', 'label', 'kind'),
  CodeLens: record('range', 'command'),
  Task: record('definition', 'scope', 'name', 'source', 'execution'),
  ProcessExecution: record('process', 'args', 'options'),
  TaskScope: { Workspace: 2 },
  tasks: { executeTask: async (task) => task },
  DiagnosticSeverity: { Error: 0, Warning: 1 },
  SymbolKind: { EnumMember: 21 },
  CompletionItemKind: { Field: 4 },
  window: {
    createOutputChannel: () => ({ append: (t) => process.stderr.write(t), appendLine: (t) => console.error(t), dispose() {} }),
    showErrorMessage: async (t) => console.error(t),
  },
  commands: {
    registerCommand: (name, f) => {
      commands[name] = f;
      return { dispose: () => delete commands[name] };
    },
    executeCommand: async (name, ...args) => commands[name](...args),
  },
  languages: {
    createDiagnosticCollection: () => ({ set: (uri, all) => said.set(uri.toString(), all), clear: () => said.clear(), dispose() {} }),
    getDiagnostics: (uri) => said.get(uri.toString()) || [],
  },
  workspace: {
    textDocuments: documents,
    workspaceFolders: [{ uri: Uri.file(dir), name: 'work' }],
    getConfiguration: () => ({ get: (key) => (key === 'path' ? vow : undefined) }),
    getWorkspaceFolder: () => vscode.workspace.workspaceFolders[0],
    createFileSystemWatcher: () => ({ onDidCreate: event('create'), onDidChange: event('write'), onDidDelete: event('delete'), dispose() {} }),
    onDidOpenTextDocument: event('open'),
    onDidCloseTextDocument: event('close'),
    onDidSaveTextDocument: event('save'),
    onDidChangeTextDocument: event('change'),
    onDidChangeWorkspaceFolders: event('folders'),
    onDidChangeConfiguration: event('configuration'),
    openTextDocument: async (uri) => {
      if (!opened(uri)) {
        documents.push(new Document(uri));
        events.open(opened(uri));
      }
      return opened(uri);
    },
    applyEdit: async (edit) => {
      for (const [uri, edits] of edit.entries()) {
        const document = await vscode.workspace.openTextDocument(uri);
        // From the end, so that each range is one of the text before and after.
        const sorted = [...edits].sort((a, b) => b.range.start.compare(a.range.start));
        const text = document.text;
        for (const e of sorted) {
          const [from, to] = [document.offsetAt(e.range.start), document.offsetAt(e.range.end)];
          document.text = document.text.slice(0, from) + e.newText + document.text.slice(to);
        }
        if (document.text === text) continue;
        document.version += 1;
        events.change({ document, contentChanges: sorted.map((e) => ({ range: e.range, text: e.newText })) });
      }
      return true;
    },
  },
  extensions: {},
};
for (const name of [
  'HoverProvider', 'DefinitionProvider', 'ReferenceProvider', 'DocumentSymbolProvider', 'WorkspaceSymbolProvider', 'CompletionItemProvider',
  'SignatureHelpProvider', 'RenameProvider', 'DocumentFormattingEditProvider', 'DocumentSemanticTokensProvider', 'CodeActionsProvider',
  'InlayHintsProvider', 'CodeLensProvider',
]) {
  vscode.languages[`register${name}`] = register(name);
}
const list = (f) => async (...args) => [(await f(...args)) || []].flat();
Object.assign(commands, {
  'vscode.executeHoverProvider': list(about('HoverProvider', 'provideHover')),
  'vscode.executeDefinitionProvider': list(about('DefinitionProvider', 'provideDefinition')),
  'vscode.executeReferenceProvider': list((uri, p) => about('ReferenceProvider', 'provideReferences')(uri, p, { includeDeclaration: true })),
  'vscode.executeDocumentSymbolProvider': list(about('DocumentSymbolProvider', 'provideDocumentSymbols')),
  'vscode.executeWorkspaceSymbolProvider': list((query) => providers.WorkspaceSymbolProvider[0].provideWorkspaceSymbols(query, never)),
  'vscode.executeCompletionItemProvider': async (uri, p) => ({ items: await about('CompletionItemProvider', 'provideCompletionItems')(uri, p) }),
  'vscode.executeSignatureHelpProvider': (uri, p) => about('SignatureHelpProvider', 'provideSignatureHelp')(uri, p),
  'vscode.executeDocumentRenameProvider': about('RenameProvider', 'provideRenameEdits'),
  'vscode.executeFormatDocumentProvider': about('DocumentFormattingEditProvider', 'provideDocumentFormattingEdits'),
  'vscode.executeCodeActionProvider': list((uri, r, kind) =>
    about('CodeActionsProvider', 'provideCodeActions')(uri, r, { diagnostics: vscode.languages.getDiagnostics(uri), only: kind && { value: kind } })),
  'vscode.executeInlayHintProvider': list(about('InlayHintsProvider', 'provideInlayHints')),
  'vscode.executeCodeLensProvider': list((uri) => about('CodeLensProvider', 'provideCodeLenses')(uri)),
  'vscode.provideDocumentSemanticTokens': about('DocumentSemanticTokensProvider', 'provideDocumentSemanticTokens'),
  'vscode.provideDocumentSemanticTokensLegend': async () => providers.DocumentSemanticTokensProvider.at(-1),
});

const load = Module._load;
Module._load = (name, ...rest) => (name === 'vscode' ? vscode : load(name, ...rest));

(async () => {
  const extension = require(path.join(__dirname, '../../../../editors/vscode/extension.js'));
  const context = { subscriptions: [] };
  const exported = extension.activate(context);
  vscode.extensions.getExtension = () => ({ exports: exported });
  await require('./scenario.js').run();
  await extension.deactivate();
  context.subscriptions.forEach((s) => s.dispose());
  // Nothing keeps the process alive now.
  console.log('done');
})().catch((e) => {
  console.error(e);
  process.exit(1);
});
