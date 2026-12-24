// Text that goes into markup. Names, literals and messages come from programs, and a link can bring a program along:
// whatever is not written in these files goes through `plain` before it reaches `innerHTML`. SPDX-License-Identifier: 0BSD
const AS = { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" };
export const plain = (s) => String(s).replace(/[&<>"']/g, (c) => AS[c]);
/** `plain`, and what stands between backquotes as code. */
export const ticked = (s) => plain(s).replace(/`([^`]+)`/g, "<code>$1</code>");
