const users = new Map([[1, { age: 30 }]]);
const u = users.get(process.argv.length);
console.log(u.age + 1);
