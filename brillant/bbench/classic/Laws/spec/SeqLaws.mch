/* $Id$ */

/* Repris du site ProB */

MACHINE SeqLaws

/* 
   MaxInt must be set to at least 4: 
   otherwise counter examples will be found 
*/

SETS
   setY = {y1,y2}
   
VARIABLES
  ff,gg
   
DEFINITIONS
  law1 ==  (dom(ff\/gg) = dom(ff) \/ dom(gg));
  law2 ==  (ran(ff\/gg) = ran(ff) \/ ran(gg));
  law3 ==  (dom(ff/\gg) <: dom(ff) /\ dom(gg));
  law4 ==  (ran(ff/\gg) <: ran(ff) /\ ran(gg));
  law5 ==  ( (ff \/ gg)~ = ff~ \/ gg~);

  law6 ==  ((dom((ff ; (gg~)))) <: dom(ff)); /*MG synrelseq */
  law7 ==  (!(xx,yy).(xx:NAT1 & yy:setY & xx|->yy : ff  =>  yy: ran(gg))
              =>  (dom((ff ; (gg~))) = dom(ff))); /*MG synrelseq */
  law8 ==  (ff : NAT1 --> setY  <=>  (ff: NAT1 +-> setY & dom(ff) = NAT1)); 
  ff_is_pf == (!(xx,yy,zz).((xx:NAT1 & yy:setY & zz:setY &
                    xx|->yy:ff & xx|->zz:ff) => (yy=zz)));
/*MG syndeftoken
  law9 ==  (ff : NAT1 +-> setY  <=> ff_is_pf);
  */
  law10 == (ff : NAT1 >->> setY  <=>  (ff : NAT1 >-> setY  &  ff~: setY >-> NAT1));
  law11 == (ff : NAT1 >+> setY  <=> (ff: NAT1 +-> setY &
                                     !(xx,yy).(xx:NAT1 & yy:NAT1 & xx/=yy & xx:dom(ff) &
                                       yy: dom(ff)  => ff(xx)/=ff(yy)))) ;
                                       
  law12 == (ff : NAT1 +->> setY  <=>  (ff: NAT1 +-> setY &
                                       !yy.(yy:setY => yy: ran(ff))))
INVARIANT

  ff: seq(setY) & gg: seq(setY) &
/*MG syndeftoken  
  law1 & law2 & law3 & law4 & law5 & 
  law6 & law7 & law8 & 
  
  law9 & law10 & law11 & law12 &
  */
  (ff: NAT1 --> setY  =>  ff: NAT1 +-> setY) &
  (ff: NAT1 >+> setY  =>  ff: NAT1 +-> setY)  &
  (ff: NAT1 >-> setY  =>  ff: NAT1 >+> setY)  &
  (ff: NAT1 >-> setY  =>  ff: NAT1 --> setY)  &
  (ff: NAT1 >->> setY  =>  ff: NAT1 --> setY) &
  (ff: NAT1 +->> setY  =>  ff: NAT1 +-> setY)  &
  (ff: NAT1 -->> setY  =>  (ff: NAT1 --> setY & ff: NAT1 +->> setY))
  
  &
  
  (ff: NAT1 +->> setY => ran(ff) = setY) &
  (ran(ff) <<: setY => not(ff: NAT1 +->> setY)) 
& (ff:NAT1-->>setY or not(ff:NAT1-->>setY)) 
& not(ff:NAT1-->>setY & not(ff:NAT1-->>setY))&
  (ff:NAT1>+>setY or not(ff:NAT1>+>setY)) 
&  not(ff:NAT1>+>setY & not(ff:NAT1>+>setY))&
  (ff:NAT1>->setY or not(ff:NAT1>->setY)) 
&  not(ff:NAT1>->setY & not(ff:NAT1>->setY))&
  (ff:NAT1+->>setY or not(ff:NAT1+->>setY)) 
&  not(ff:NAT1+->>setY & not(ff:NAT1+->>setY))&
  (ff:NAT1>->>setY or not(ff:NAT1>->>setY)) 
&  not(ff:NAT1>->>setY & not(ff:NAT1>->>setY))&
  (ff:NAT1-->setY or not(ff:NAT1-->setY)) 
&  not(ff:NAT1-->setY & not(ff:NAT1-->setY))&
  (ff:NAT1+->setY or not(ff:NAT1+->setY)) 
&  not(ff:NAT1+->setY & not(ff:NAT1+->setY))&
  
  (!xx.(xx:NAT1 & xx:dom(ff) => ff(xx):ran(ff))) &
  
  (dom(ff) = {xx | xx: NAT1 & #yy.(yy:setY & xx|->yy:ff)}) &
  (ran(ff) = {yy | yy: setY & #xx.(xx:NAT1 & xx|->yy:ff)}) &
  
  /* ---------------------------------------- */
  
  size(rev(ff)) = size(ff) &
  rev(rev(ff)) = ff &
  
  (ff=gg => (dom(ff)=dom(gg) & ran(ff)=ran(gg) & size(ff) = size(gg))) &
  
  ((ff=gg & ff/= <>) => (tail(ff)=tail(gg) & front(ff)=front(gg))) &
  
  (ff/=<> => (first(ff) = last(rev(ff)) & last(ff) = first(rev(ff)))) &
  
  (ff: seq1(setY) <=> ff/=<>) &
  
  (ff: iseq(setY) <=>  (card(ran(ff)) = size(ff))) /* MG bug_cardpar */ &
  
  (ff: perm(setY) <=>  (ff: iseq(setY) & size(ff) = card(setY))) &
  
  (ff /=<> => (front(ff) <- last(ff) = ff)) &
  
  (ff /=<> => (first(ff) -> tail(ff) = ff)) &

  (conc([ ff, [y1]]) = ff<-y1)

INITIALISATION

  ff,gg := <>,<>
  
OPERATIONS
  /* ispf = PRE ff: NAT1+->setY THEN skip END;
  nispf = PRE not(ff: NAT1+->setY) THEN skip END;
  istf = PRE ff: NAT1-->setY THEN skip END;
  nistf = PRE not(ff: NAT1-->setY) THEN skip END;
  is_total = PRE dom(ff)=NAT1 THEN skip END;
  df <-- domff = BEGIN df := dom(ff) END;
  n1 <-- n1 = BEGIN n1 := NAT1 END; */
  
  add_ff(xx) = PRE xx:setY & size(ff)<4 THEN
                     ff := ff ^ [xx]
               END;
  tail_ff = PRE ff/=[] THEN ff := tail(ff) END;
  revff = BEGIN ff := rev(ff) END;
  add_gg(xx) = PRE xx:setY & size(gg)<3 THEN
                     gg := gg ^ [xx]
               END
                  
END
