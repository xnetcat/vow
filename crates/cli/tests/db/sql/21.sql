select typeof(floor(0.0)), typeof(floor(-0.0)), typeof(floor(2.5)), typeof(floor(2)), typeof(floor(3e18));
select typeof(ceil('2.0')), typeof(ceil('2')), typeof(ceil('1e2')), typeof(ceil(' 7 ')), typeof(trunc('-0.0'));
select floor('a'), ceil(''), trunc('1a'), sqrt('x'), floor(x'31'), ln('a'), pow('a', 2), mod(5, 'b');
select floor(null), sqrt(-4), ln(0), log(-1), log2(0), mod(5, 0), sign('a'), sign('-2'), sign(x'31');
select floor(-2.5), ceil(-2.5), trunc(-2.5), floor('2.5'), sqrt('4'), pow('2', 3), mod('7', 4);
select typeof(mod(7, 4)), typeof(pow(2, 3)), typeof(sqrt(4)), typeof(sign(2.5));
