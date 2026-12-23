// What `site.vow` needs from the browser.
export const imports = { own: { shout: { params: ["str"], result: "unit", fn: (s) => { (window.shouts ??= []).push(s); } } } };
export const effects = { double: async (text) => text + text };
