MACHINE
	FuncCall

VARIABLES
	ff

INVARIANT
	ff = ff(xx,yy,zz)
&	ff = ff(xx,yy,zz) [aa]
&	ff = ff(xx,yy,zz)~[aa]
&	ff = ff ~ (xx,yy,zz)~[aa]
&	ff = ff ~ (xx,yy,zz) [aa]
&	ff = ff  (xx) (yy,zz)
&	ff = ff ~ (xx) (yy,zz)~[aa]

INITIALISATION
ff :(
	ff = ff(xx,yy,zz)
&	ff = ff(xx,yy,zz) [aa]
&	ff = ff(xx,yy,zz)~[aa]
&	ff = ff ~ (xx,yy,zz)~[aa]
&	ff = ff ~ (xx,yy,zz) [aa]
&	ff = ff  (xx) (yy,zz)
&	ff = ff ~ (xx) (yy,zz)~[aa]
)

OPERATIONS

OP =
	ff(xx)

END
