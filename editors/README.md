# Editor support

[`docs/EDITORS.md`](../docs/EDITORS.md) says how to set up each editor.

- `vscode/` is the VS Code extension: `extension.js` is a client of `vow lsp` without a build step
  or dependencies. The test suite runs a user's session with a stand-in for VS Code
  (`crates/cli/tests/vscode/`); after a change also run it in the real one, as
  `scenario.js` there says.
- `vscode/syntaxes/vow.tmLanguage.json` is a TextMate grammar, which other editors read too.
  `crates/cli/tests/editors.rs` compares its keywords and operators with the lexer
  (`crates/syntax/src/lexer.rs`), so that a new keyword fails the tests until the grammar has it.
- `zed/` is an extension for Zed, which starts `vow lsp`.
