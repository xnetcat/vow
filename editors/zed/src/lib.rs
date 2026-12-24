//! Tells Zed how to start `vow lsp`: the compiler of the settings, or the one in the `PATH`.

use zed_extension_api::{self as zed, settings::LspSettings, LanguageServerId, Result};

struct Vow;

impl zed::Extension for Vow {
    fn new() -> Self {
        Vow
    }

    fn language_server_command(&mut self, id: &LanguageServerId, worktree: &zed::Worktree) -> Result<zed::Command> {
        let set = LspSettings::for_worktree(id.as_ref(), worktree).ok().and_then(|s| s.binary).and_then(|b| b.path);
        let command = set.or_else(|| worktree.which("vow")).ok_or("`vow` is not in the PATH; set `lsp.vow.binary.path`")?;
        Ok(zed::Command { command, args: vec!["lsp".into()], env: worktree.shell_env() })
    }
}

zed::register_extension!(Vow);
