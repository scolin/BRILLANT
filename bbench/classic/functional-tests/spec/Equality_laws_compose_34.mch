MACHINE Equality_laws_compose_34
SETS ss;tt;uu;vv;ww;zz
CONSTANTS pp,qq,hh,kk
PROPERTIES pp : ss <-> tt & qq : uu <-> vv & hh : tt <-> ww & kk : vv <-> zz 
ASSERTIONS ((pp || qq);(hh || kk)) = ((pp;hh) || (qq;kk))
END
