create table t(a integer, b text, c integer); insert into t values (1,'x',5),(1,'y',5),(2,'x',6);
select *, count(*) from t group by 1 order by 1;
select *, count(*) from t group by 2 order by 2;
select a, t.*, count(*) from t group by 4 order by 4;
select t.*, count(*) from t group by 5;
select count(*), * from t group by 3 order by 3;
select *, c + 1 from t group by 4 order by 4;
