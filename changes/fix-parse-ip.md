### Repaired

- `net.parse_v4` took `-0` for a number, so `1.2.3.-0` was an address, and in `net.parse_v6` `::ffff:1.2.3.-0`. So did what reads an address with
  them, such as `net.parse_ip`.
