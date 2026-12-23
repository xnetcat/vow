// Counts the lines, words and bytes of the file named in the first argument. A word is a
// longest run of bytes that are not spaces. The file is read in pieces of 64 KiB.

using System;
using System.IO;

static class Program
{
    static bool IsSpace(byte b) => b == ' ' || (uint)(b - 9) < 5;

    static int Main(string[] args)
    {
        if (args.Length < 1) return 1;
        // Without a buffer of its own: every read is one of the system.
        using var file = new FileStream(args[0], FileMode.Open, FileAccess.Read, FileShare.Read, 0);
        var buffer = new byte[65536];
        long lines = 0, words = 0, bytes = 0;
        bool inside = false;
        while (true)
        {
            int count = file.Read(buffer, 0, buffer.Length);
            if (count == 0) break;
            foreach (byte b in buffer.AsSpan(0, count))
            {
                if (IsSpace(b))
                {
                    if (b == '\n') lines++;
                    inside = false;
                }
                else
                {
                    if (!inside) words++;
                    inside = true;
                }
            }
            bytes += count;
        }
        Console.Write($"{lines}\n{words}\n{bytes}\n");
        return 0;
    }
}
