// The VS Code side of `vow lsp`: it starts the server, keeps the open texts the same on both
// sides, and turns answers into what VS Code shows. It speaks the protocol itself, so the
// extension needs neither a build nor dependencies.
'use strict';

const path = require('path');
const vscode = require('vscode');
const { spawn } = require('child_process');

// The numbers of LSP are those of VS Code, one higher, in all of its lists.
const code = (n) => n - 1;

const position = (p) => new vscode.Position(p.line, p.character);
const range = (r) => new vscode.Range(position(r.start), position(r.end));
const location = (l) => new vscode.Location(vscode.Uri.parse(l.uri), range(l.range));
const edit = (e) => new vscode.TextEdit(range(e.range), e.newText);

function markdown(content) {
  // Comments of the program are shown, and nothing in them is run.
  return new vscode.MarkdownString(content.value);
}

function workspaceEdit(found) {
  const out = new vscode.WorkspaceEdit();
  for (const { textDocument, edits } of found.documentChanges) out.set(vscode.Uri.parse(textDocument.uri), edits.map(edit));
  return out;
}

function symbol(s) {
  const out = new vscode.DocumentSymbol(s.name, s.detail || '', code(s.kind), range(s.range), range(s.selectionRange));
  out.children = (s.children || []).map(symbol);
  return out;
}

function diagnostic(d) {
  const out = new vscode.Diagnostic(range(d.range), d.message, code(d.severity));
  out.code = d.code;
  out.source = d.source;
  if (d.tags) out.tags = d.tags;
  return out;
}

function hint(h) {
  const out = new vscode.InlayHint(position(h.position), h.label, h.kind);
  out.tooltip = h.tooltip;
  return out;
}

function lens(l) {
  return new vscode.CodeLens(range(l.range), l.command);
}

/** What a lens starts: `vow run`, `vow test` or `vow bench` in a terminal. */
function start(verb, { file, name }) {
  const folder = vscode.workspace.getWorkspaceFolder(vscode.Uri.file(file));
  const args = [verb, file, ...(name === undefined ? [] : ['--filter', name, '--exact'])];
  const title = `${verb} ${name === undefined ? path.basename(file) : name}`;
  // Without a shell: no name means anything else.
  const process = new vscode.ProcessExecution(compiler(), args, { cwd: folder ? folder.uri.fsPath : path.dirname(file) });
  const task = new vscode.Task({ type: 'vow', verb, file, name }, folder || vscode.TaskScope.Workspace, title, 'vow', process);
  task.presentationOptions = { clear: true };
  return vscode.tasks.executeTask(task);
}

const compiler = () => vscode.workspace.getConfiguration('vow').get('path') || 'vow';

function completion(c) {
  const out = new vscode.CompletionItem(c.label, code(c.kind));
  out.detail = c.detail;
  out.documentation = c.documentation;
  out.sortText = c.sortText;
  out.range = range(c.textEdit.range);
  out.insertText = c.textEdit.newText;
  return out;
}

function signatureHelp(found) {
  const out = new vscode.SignatureHelp();
  out.signatures = found.signatures.map((s) => {
    const one = new vscode.SignatureInformation(s.label, s.documentation);
    one.parameters = s.parameters.map((p) => new vscode.ParameterInformation(p.label));
    return one;
  });
  out.activeSignature = found.activeSignature;
  out.activeParameter = found.activeParameter;
  return out;
}

const CAPABILITIES = {
  general: { positionEncodings: ['utf-16'] },
  workspace: { workspaceEdit: { documentChanges: true }, workspaceFolders: true },
  textDocument: {
    hover: { contentFormat: ['markdown'] },
    documentSymbol: { hierarchicalDocumentSymbolSupport: true },
    rename: { prepareSupport: true },
    signatureHelp: { signatureInformation: { parameterInformation: { labelOffsetSupport: true } } },
  },
};

/** One process of `vow lsp`. `ended` is called once, with a text if it was not asked to end. */
class Server {
  constructor(command, log, onDiagnostics, ended) {
    this.log = log;
    this.onDiagnostics = onDiagnostics;
    this.ended = ended;
    this.stopping = false;
    this.next = 1;
    this.waiting = new Map();
    this.chunks = [];
    this.size = 0;
    this.length = -1;
    this.process = spawn(command, ['lsp'], { stdio: ['pipe', 'pipe', 'pipe'] });
    this.process.on('error', (e) => this.end(`cannot start \`${command} lsp\`: ${e.message}`));
    this.process.on('close', (status, signal) => this.end(`\`${command} lsp\` ended with ${signal || `status ${status}`}`));
    this.process.stdin.on('error', () => {});
    this.process.stderr.on('data', (d) => log.append(d.toString()));
    this.process.stdout.on('data', (d) => this.read(d));
  }

  end(why) {
    if (!this.ended) return;
    const ended = this.ended;
    this.ended = undefined;
    for (const { reject } of this.waiting.values()) reject(new Error(why));
    this.waiting.clear();
    ended(this.stopping ? undefined : why);
  }

  /** Takes messages out of the bytes that came: a header, an empty line, `Content-Length` bytes. */
  read(chunk) {
    this.chunks.push(chunk);
    this.size += chunk.length;
    for (;;) {
      if (this.length < 0) {
        const all = Buffer.concat(this.chunks);
        this.chunks = [all];
        const end = all.indexOf('\r\n\r\n');
        if (end < 0) return;
        const found = /content-length: *(\d+)/i.exec(all.toString('latin1', 0, end));
        if (!found) {
          this.log.appendLine('a message without a length');
          this.process.kill();
          return;
        }
        this.length = Number(found[1]);
        this.chunks = [all.subarray(end + 4)];
        this.size = this.chunks[0].length;
      }
      if (this.size < this.length) return;
      const all = Buffer.concat(this.chunks);
      const body = all.toString('utf8', 0, this.length);
      this.chunks = [all.subarray(this.length)];
      this.size = this.chunks[0].length;
      this.length = -1;
      this.message(JSON.parse(body));
    }
  }

  message(m) {
    if (m.method === 'textDocument/publishDiagnostics') {
      this.onDiagnostics(m.params);
    } else if (m.method !== undefined && m.id !== undefined) {
      this.send({ id: m.id, error: { code: -32601, message: `\`${m.method}\` is not supported` } });
    } else if (m.id !== undefined && m.id !== null) {
      const waiting = this.waiting.get(m.id);
      this.waiting.delete(m.id);
      if (!waiting) return;
      if (m.error) waiting.reject(Object.assign(new Error(m.error.message), { code: m.error.code }));
      else waiting.resolve(m.result);
    }
  }

  send(m) {
    const body = Buffer.from(JSON.stringify({ jsonrpc: '2.0', ...m }));
    if (this.process.stdin.writable) this.process.stdin.write(Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`), body]));
  }

  notify(method, params) {
    this.send({ method, params });
  }

  /** The answer to a request, which stops when `token` says so. */
  request(method, params, token) {
    if (!this.ended) return Promise.reject(new Error('`vow lsp` is not running'));
    const id = this.next++;
    return new Promise((resolve, reject) => {
      const listener = token && token.onCancellationRequested(() => this.notify('$/cancelRequest', { id }));
      const done = (f) => (x) => {
        if (listener) listener.dispose();
        f(x);
      };
      this.waiting.set(id, { resolve: done(resolve), reject: done(reject) });
      this.send({ id, method, params });
    });
  }

  async initialize(folders, options) {
    const uris = folders.map((f) => ({ uri: f.uri.toString(), name: f.name }));
    const params = { processId: process.pid, rootUri: uris.length ? uris[0].uri : null, workspaceFolders: uris, capabilities: CAPABILITIES, initializationOptions: options };
    const { capabilities } = await this.request('initialize', params);
    this.notify('initialized', {});
    return capabilities;
  }

  /** Lets the server end by itself, and ends it when that takes too long. */
  async stop() {
    this.stopping = true;
    const timer = setTimeout(() => this.process.kill(), 2000);
    const closed = new Promise((resolve) => this.process.once('close', resolve));
    this.request('shutdown', null).then(() => this.notify('exit', null), () => this.process.kill());
    if (this.process.exitCode === null && this.process.signalCode === null && this.process.pid !== undefined) await closed;
    clearTimeout(timer);
  }
}

const FIX_ALL = vscode.CodeActionKind.SourceFixAll.append('vow');
const SELECTOR = { language: 'vow', scheme: 'file' };
const isOurs = (document) => document.languageId === 'vow' && document.uri.scheme === 'file';

/** The features, on whichever server runs. */
class Client {
  constructor(context) {
    this.log = vscode.window.createOutputChannel('Vow');
    this.diagnostics = vscode.languages.createDiagnosticCollection('vow');
    this.server = undefined;
    // Those of the present server, which says what it can do.
    this.features = [];
    // When it ended by itself.
    this.ends = [];
    this.starting = Promise.resolve();
    const on = (event, method, params) => event((e) => this.server && this.notify(method, params, e));
    const id = (d) => ({ uri: d.uri.toString() });
    context.subscriptions.push(
      this.log,
      this.diagnostics,
      on(vscode.workspace.onDidOpenTextDocument, 'textDocument/didOpen', (d) => isOurs(d) && this.opened(d)),
      on(vscode.workspace.onDidCloseTextDocument, 'textDocument/didClose', (d) => isOurs(d) && { textDocument: id(d) }),
      on(vscode.workspace.onDidSaveTextDocument, 'textDocument/didSave', (d) => isOurs(d) && { textDocument: id(d) }),
      on(vscode.workspace.onDidChangeTextDocument, 'textDocument/didChange', ({ document, contentChanges }) => {
        const changes = contentChanges.map((c) => ({ range: { start: c.range.start, end: c.range.end }, text: c.text }));
        return isOurs(document) && { textDocument: { ...id(document), version: document.version }, contentChanges: changes };
      }),
      on(vscode.workspace.onDidChangeWorkspaceFolders, 'workspace/didChangeWorkspaceFolders', ({ added, removed }) => {
        const all = (folders) => folders.map((f) => ({ uri: f.uri.toString(), name: f.name }));
        return { event: { added: all(added), removed: all(removed) } };
      }),
      vscode.workspace.onDidChangeConfiguration((e) => ['vow.path', 'vow.lint', 'vow.hints'].some((k) => e.affectsConfiguration(k)) && this.restart()),
      vscode.commands.registerCommand('vow.restart', () => this.restart()),
      ...['run', 'test', 'bench'].map((verb) => vscode.commands.registerCommand(`vow.${verb}`, (what) => start(verb, what))),
    );
    const watcher = vscode.workspace.createFileSystemWatcher('**/{*.vow,vow.pkg,vow.lock}');
    const changed = (type) => (uri) => this.server && this.server.notify('workspace/didChangeWatchedFiles', { changes: [{ uri: uri.toString(), type }] });
    context.subscriptions.push(watcher, watcher.onDidCreate(changed(1)), watcher.onDidChange(changed(2)), watcher.onDidDelete(changed(3)));
  }

  notify(method, params, event) {
    const found = params(event);
    if (found) this.server.notify(method, found);
  }

  opened(d) {
    return { textDocument: { uri: d.uri.toString(), languageId: 'vow', version: d.version, text: d.getText() } };
  }

  /** Ends the server, if one runs, and starts one. Calls wait for each other. */
  restart() {
    this.ends = [];
    this.starting = this.starting.then(() => this.stop()).then(() => this.start());
    return this.starting;
  }

  async start() {
    const command = compiler();
    const settings = vscode.workspace.getConfiguration('vow');
    const options = { commands: true, lint: settings.get('lint') !== false, hints: settings.get('hints') || 'types' };
    let server;
    const ended = (why) => {
      if (this.server === server) this.gone();
      if (why) this.failed(why);
    };
    server = new Server(command, this.log, (said) => this.said(server, said), ended);
    let can;
    try {
      can = await server.initialize(vscode.workspace.workspaceFolders || [], options);
    } catch (e) {
      this.log.appendLine(e.message);
      return;
    }
    this.server = server;
    for (const d of vscode.workspace.textDocuments) if (isOurs(d)) server.notify('textDocument/didOpen', this.opened(d));
    this.features = this.register(can);
  }

  async stop() {
    const server = this.server;
    this.gone();
    if (server) await server.stop();
  }

  gone() {
    this.server = undefined;
    for (const f of this.features) f.dispose();
    this.features = [];
    this.diagnostics.clear();
  }

  /** The server ended by itself. It starts again, unless it keeps doing that. */
  failed(why) {
    this.log.appendLine(why);
    const now = Date.now();
    this.ends = this.ends.filter((t) => now - t < 180000).concat(now);
    if (why.startsWith('cannot start') || this.ends.length > 4) {
      const hint = why.startsWith('cannot start') ? ' Set `vow.path` to the compiler.' : '';
      vscode.window.showErrorMessage(`Vow: ${why}.${hint}`, 'Restart').then((chosen) => chosen && this.restart());
      return;
    }
    this.starting = this.starting.then(() => this.server || this.start());
  }

  said(server, { uri, version, diagnostics }) {
    if (this.server !== server) return;
    const known = vscode.Uri.parse(uri);
    const open = vscode.workspace.textDocuments.find((d) => d.uri.toString() === known.toString());
    // What is said about an old text would be shown at wrong places, and the next comes soon.
    if (open && version !== undefined && version !== open.version) return;
    this.diagnostics.set(known, diagnostics.map(diagnostic));
  }

  register(can) {
    const about = (d) => ({ textDocument: { uri: d.uri.toString() } });
    const at = (d, p) => ({ ...about(d), position: { line: p.line, character: p.character } });
    // What cannot be answered now (the text changed, nothing is known) shows nothing.
    const ask = async (method, params, token, turn) => {
      if (!this.server) return undefined;
      try {
        const found = await this.server.request(method, params, token);
        return found === null ? undefined : turn(found);
      } catch (e) {
        if (e.code !== -32800 && e.code !== -32801) this.log.appendLine(`${method}: ${e.message}`);
        return undefined;
      }
    };
    // Why something cannot be renamed is for the user.
    const insist = async (method, params, token, turn) => turn(await this.server.request(method, params, token));
    const { legend } = can.semanticTokensProvider;
    const tokens = (found) => new vscode.SemanticTokens(new Uint32Array(found.data));
    const all = (turn) => (found) => found.map(turn);
    const l = vscode.languages;
    return [
      l.registerHoverProvider(SELECTOR, {
        provideHover: (d, p, t) => ask('textDocument/hover', at(d, p), t, (h) => new vscode.Hover(markdown(h.contents), range(h.range))),
      }),
      l.registerDefinitionProvider(SELECTOR, { provideDefinition: (d, p, t) => ask('textDocument/definition', at(d, p), t, all(location)) }),
      l.registerReferenceProvider(SELECTOR, {
        provideReferences: (d, p, context, t) =>
          ask('textDocument/references', { ...at(d, p), context: { includeDeclaration: context.includeDeclaration } }, t, all(location)),
      }),
      l.registerDocumentSymbolProvider(SELECTOR, { provideDocumentSymbols: (d, t) => ask('textDocument/documentSymbol', about(d), t, all(symbol)) }),
      l.registerWorkspaceSymbolProvider({
        provideWorkspaceSymbols: (query, t) =>
          ask('workspace/symbol', { query }, t, all((s) => new vscode.SymbolInformation(s.name, code(s.kind), '', location(s.location)))),
      }),
      l.registerCompletionItemProvider(
        SELECTOR,
        { provideCompletionItems: (d, p, t) => ask('textDocument/completion', at(d, p), t, (found) => found.items.map(completion)) },
        ...can.completionProvider.triggerCharacters,
      ),
      l.registerSignatureHelpProvider(
        SELECTOR,
        { provideSignatureHelp: (d, p, t) => ask('textDocument/signatureHelp', at(d, p), t, signatureHelp) },
        ...can.signatureHelpProvider.triggerCharacters,
      ),
      l.registerRenameProvider(SELECTOR, {
        prepareRename: (d, p, t) => insist('textDocument/prepareRename', at(d, p), t, (r) => ({ range: range(r.range), placeholder: r.placeholder })),
        provideRenameEdits: (d, p, newName, t) => insist('textDocument/rename', { ...at(d, p), newName }, t, workspaceEdit),
      }),
      l.registerDocumentFormattingEditProvider(SELECTOR, {
        provideDocumentFormattingEdits: (d, options, t) => ask('textDocument/formatting', { ...about(d), options }, t, all(edit)),
      }),
      l.registerDocumentSemanticTokensProvider(
        SELECTOR,
        { provideDocumentSemanticTokens: (d, t) => ask('textDocument/semanticTokens/full', about(d), t, tokens) },
        new vscode.SemanticTokensLegend(legend.tokenTypes, legend.tokenModifiers),
      ),
      l.registerCodeActionsProvider(
        SELECTOR,
        {
          provideCodeActions: (d, r, context, t) => {
            const only = context.only && { only: [context.only.value] };
            const params = { ...about(d), range: { start: r.start, end: r.end }, context: { diagnostics: [], ...only } };
            const turn = (a) => {
              const out = new vscode.CodeAction(a.title, a.kind === 'quickfix' ? vscode.CodeActionKind.QuickFix : FIX_ALL);
              out.edit = workspaceEdit(a.edit);
              out.isPreferred = a.isPreferred;
              out.diagnostics = context.diagnostics.filter((x) => x.source.startsWith('vow') && x.range.intersection(r));
              return out;
            };
            return ask('textDocument/codeAction', params, t, all(turn));
          },
        },
        { providedCodeActionKinds: [vscode.CodeActionKind.QuickFix, FIX_ALL] },
      ),
      l.registerInlayHintsProvider(SELECTOR, {
        provideInlayHints: (d, r, t) => ask('textDocument/inlayHint', { ...about(d), range: { start: r.start, end: r.end } }, t, all(hint)),
      }),
      l.registerCodeLensProvider(SELECTOR, { provideCodeLenses: (d, t) => ask('textDocument/codeLens', about(d), t, all(lens)) }),
    ];
  }
}

let client;

exports.activate = (context) => {
  client = new Client(context);
  // VS Code does not wait for the compiler.
  client.restart();
  return { client };
};

exports.deactivate = () => client && client.stop();
