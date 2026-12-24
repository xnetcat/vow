// The switch between daylight and the ultraviolet lamp. SPDX-License-Identifier: 0BSD
export function lamp(button) {
  const root = document.documentElement;
  const lit = () => root.dataset.lamp === "on";
  button.setAttribute("aria-pressed", String(lit()));
  button.onclick = () => {
    root.dataset.lamp = lit() ? "off" : "on";
    button.setAttribute("aria-pressed", String(lit()));
    try { localStorage.lamp = root.dataset.lamp; } catch { /* a private window */ }
    dispatchEvent(new Event("vow-lamp"));
  };
}
