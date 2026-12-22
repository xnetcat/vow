using System;

User? u = Find(Environment.GetCommandLineArgs().Length + 1);
Console.WriteLine(u.Age + 1);
static User? Find(int id) => id == 1 ? new User(30) : null;
record User(int Age);
