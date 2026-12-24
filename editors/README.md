# Editor support

`vscode/` is a VS Code extension for `.vow` files: highlighting, comments and brackets. It has
no build step and no dependencies. To use it from a clone, link it into the extensions folder
and restart VS Code:

```sh
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/xnetcat.vow-0.1.0
```

`vscode/syntaxes/vow.tmLanguage.json` is a TextMate grammar, which other editors read too.
`crates/cli/tests/editors.rs` compares its keywords and operators with the lexer
(`crates/syntax/src/lexer.rs`), so that a new keyword fails the tests until the grammar has it.
