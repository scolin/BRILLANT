MACHINE Equality_laws_compose_35
SETS ss;tt;uu;vv;ww
CONSTANTS pp,qq,hh,kk
PROPERTIES pp : ss <-> tt & qq : ss <-> uu & hh : tt <-> vv & kk : uu <-> ww
ASSERTIONS ((pp >< qq);(hh || kk)) = (pp;hh) >< (qq;kk)
END
