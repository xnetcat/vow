// The switch between light and dark. SPDX-License-Identifier: 0BSD
const root = document.documentElement, button = document.querySelector(".theme");
const say = () => button.setAttribute("aria-label", root.dataset.theme === "dark" ? "Use light colours" : "Use dark colours");
button.onclick = () => {
  root.dataset.theme = root.dataset.theme === "dark" ? "light" : "dark";
  // What the system says anyway need not be kept.
  try {
    if ((root.dataset.theme === "dark") === matchMedia("(prefers-color-scheme: dark)").matches) localStorage.removeItem("theme");
    else localStorage.theme = root.dataset.theme;
  } catch { /* a private window */ }
  dispatchEvent(new Event("vow-theme"));
};
addEventListener("vow-theme", say);
say();
