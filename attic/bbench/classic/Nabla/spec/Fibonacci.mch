/*?
	Definition de la fonction dite 'Fibonacci'
	Mathematiques discretes - fonction Recursive

	(c) NaBLa Project - mai 2004
            C. Attiogbe
?*/

MACHINE
	Fibonacci
CONSTANTS
	fibo
PROPERTIES
	fibo : NAT --> NAT
&	fibo(0) = 0
&	fibo(1) = 1
&	!nn.(nn : NAT & nn>= 0 => fibo(nn+2) = fibo(nn+1) + fibo(nn))

OPERATIONS

res <-- fibonacci(nn)= /*? The public operation to compute Fibonacci ?*/
	PRE
		nn : NAT
	THEN
		res := fibo(nn)
	END
END

/*?
Component Status par Atelier B - 3.6
+------------------+-------+------+-------+-------+------+-----+
|                  | NbObv | NbPO | NbPRi | NbPRa | NbUn | %Pr |
+------------------+-------+------+-------+-------+------+-----+
|   Initialisation |     1 |    0 |     0 |     0 |    0 | 100 |
|   Fibonacci      |     1 |    0 |     0 |     0 |    0 | 100 |
+------------------+-------+------+-------+-------+------+-----+
| fibonacci        |     2 |    0 |     0 |     0 |    0 | 100 |
+------------------+-------+------+-------+-------+------+-----+
?*/
