using System;

using System.IO;
var stream = new MemoryStream(new byte[] { 1, 2, 3 });
stream.Dispose();
Console.WriteLine(stream.ReadByte());
