 

Require Import Blib.

Theorem op:
forall CAP DT M1 M2 N1 N2 NB_PUMP PNOMINAL PUMP1 PUMP2 PUMP3 PUMP4 U1 U2 WMAX acq_pcl_0 acq_pop_0 acq_rfam acq_rim acq_rr acq_rrm pump_number rc rfam rfm rim rok rpcl_0 rpop_0 rr rram rrm rtk, ( 
 (In BN pump_number) -> 
(In BBOOL rtk) -> 
(In BBOOL rok) -> 
(In BN1 N1) -> 
(In BN1 N2) -> 
(In BN1 M1) -> 
(In BN1 M2) -> 
(In BN1 CAP) -> 
(N1 < N2) -> 
(M1 < M2) -> 
(M1 < N1) -> 
(N2 < M2) -> 
(M2 < CAP) -> 
(In BN NB_PUMP) -> 
(NB_PUMP = 4) -> 
(In BN PUMP1) -> 
(In BN PUMP2) -> 
(In BN PUMP3) -> 
(In BN PUMP4) -> 
(PUMP1 = 1) -> 
(PUMP2 = 2) -> 
(PUMP3 = 3) -> 
(PUMP4 = 4) -> 
(In (interval 1 NB_PUMP) PUMP1) -> 
(In (interval 1 NB_PUMP) PUMP2) -> 
(In (interval 1 NB_PUMP) PUMP3) -> 
(In (interval 1 NB_PUMP) PUMP4) -> 
(In BN1 WMAX) -> 
(In BN1 U1) -> 
(In BN1 U2) -> 
(In BN1 DT) -> 
(In BN1 PNOMINAL) -> 
(In BN1 (PNOMINAL + (PNOMINAL + (PNOMINAL + PNOMINAL)))) -> 
(In BN1 ((PNOMINAL + (PNOMINAL + (PNOMINAL + PNOMINAL))) * DT)) -> 
(In BN1 (U2 * DT)) -> 
(In BN1 (U1 * DT)) -> 
(In BN1 (U1 * (DT + WMAX))) -> 
((U2 * DT) <= WMAX) -> 
(In BN1 (2 * WMAX)) -> 
(In BN1 (WMAX * DT)) -> 
(In BN1 (U1 * (DT * DT))) -> 
(In BN1 (U2 * (DT * DT))) -> 
(In BN1 ((U1 * (DT * (DT + 1))) / 2)) -> 
(In BN1 ((U2 * (DT * (DT + 1))) / 2)) -> 
(In BN1 (4 * (PNOMINAL + ((1 + (U2 * (DT * DT))) / 2)))) -> 
(In BN1 (CAP + (4 * (PNOMINAL * (DT + ((1 + (U2 * (DT * DT))) / 2)))))) -> 
(In BZ ((1 + (U2 * (DT * DT))) / (2 - (WMAX * DT)))) -> 
(In BN1 (CAP + (4 * (PNOMINAL * DT)))) -> 
(In BZ (- (WMAX * (DT + ((1 + (U2 * (DT * DT))) / 2))))) -> 
(In BBOOL rim) -> 
(In BBOOL rrm) -> 
(In BBOOL rr) -> 
(In BBOOL rpop_0) -> 
(In BBOOL rpcl_0) -> 
(In BBOOL rc) -> 
(In BBOOL rfm) -> 
(In BBOOL rram) -> 
(In BBOOL rfam) -> 
(In BBOOL rok) -> 
(In BBOOL rtk) -> 
(In (interval 1 NB_PUMP) pump_number)
  -> (
 (~ (((rok = false) /\ ((app acq_rrm (pump_number) _) = true))) -> (~ ((acq_pop_0 = true)) -> ((acq_pcl_0 = true) -> (~ ((((app acq_rr (pump_number) _) = false) /\ ((rok = true) \/ ((app acq_rrm (pump_number) _) = true)))) -> (~ (((((app acq_rr (pump_number) _) <> false) /\ ((rok = true) \/ ((app acq_rrm (pump_number) _) = true))) \/ ((rfm = true) /\ ((app acq_rfam (pump_number) _) = false)))) -> (~ (((((app acq_rim (pump_number) _) = true) /\ ((rok = false) \/ ((app acq_rrm (pump_number) _) = false))) /\ (((app acq_rfam (pump_number) _) = false) \/ (rfm = true)))) -> ~ (forall rok_fresh_0000, ((((In BBOOL rok_fresh_0000) -> forall rtk_fresh_0000, ((((In BBOOL rtk_fresh_0000) -> ~ ((true = true))))))))))))))) ) )
 .
try intuition || red ;  red ; red ; omega.
Qed.
 