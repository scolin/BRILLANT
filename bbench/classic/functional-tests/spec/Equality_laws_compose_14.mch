MACHINE Equality_laws_compose_14
SETS ss;tt;uu
CONSTANTS xx,yy,rr
PROPERTIES rr : ss <-> tt & xx : ss & yy : uu
ASSERTIONS (rr;{xx|->yy}) = rr~[{xx}] * {yy}
/* There might be a typing error here */
END
