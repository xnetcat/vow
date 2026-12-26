-- Numbers at the ends of 64 bits, where a sum in std/sqlite would not fit.
create table t(a integer);
insert into t values(3),(1),(2),(9223372036854775807),(-9223372036854775808);
select a from t order by a limit 9223372036854775807 offset 1;
select a from t order by a limit 2 offset 9223372036854775807;
select a from t limit 9223372036854775807 offset 4;
select a from t order by a limit -9223372036854775808 offset -9223372036854775808;
select printf('%x %X %o %u', -1, -9223372036854775808, -1, -1);
select printf('%d %,d', -9223372036854775808, 9223372036854775807);
select date('9223372036854775807', 'unixepoch'), date(9223372036854775807, 'unixepoch', '+1 day');
select datetime('-9223372036854775808', 'unixepoch', '-9223372036854775808 days', '+1 month');
select date('2000-01-01', '+9223372036854775807 days'), date('2000-01-01', '-9223372036854775808 months');
select 9223372036854775807 + 1, -9223372036854775808 - 1, 9223372036854775807 * -9223372036854775808;
select -(-9223372036854775808), -9223372036854775808 / -1, -9223372036854775808 % -1;
select sum(a) from t where a < 9;
select round(-9.3e18), round(9.3e18, 2);
