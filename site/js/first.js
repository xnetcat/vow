// Before the first line is drawn: whether the lamp is on (lamp.js). SPDX-License-Identifier: 0BSD
{
  const saved = (() => { try { return localStorage.lamp; } catch { /* a private window */ } })();
  if (saved ? saved === "on" : matchMedia("(prefers-color-scheme: dark)").matches) document.documentElement.dataset.lamp = "on";
}
