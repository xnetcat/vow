// Before anything is drawn: light or dark, as the system says or as it was chosen here (theme.js). SPDX-License-Identifier: 0BSD
{
  const root = document.documentElement, night = matchMedia("(prefers-color-scheme: dark)");
  const saved = () => { try { return localStorage.theme; } catch { /* a private window */ } };
  const set = () => { root.dataset.theme = saved() ?? (night.matches ? "dark" : "light"); };
  set();
  night.addEventListener("change", () => { set(); dispatchEvent(new Event("vow-theme")); });
}
