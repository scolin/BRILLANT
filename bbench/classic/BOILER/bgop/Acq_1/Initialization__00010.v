 

Require Import Blib.

Theorem op:
forall CAP DT M1 M2 N1 N2 NB_PUMP PNOMINAL PUMP1 PUMP2 PUMP3 PUMP4 U1 U2 WMAX, ( 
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
(In BZ (- (WMAX * (DT + ((1 + (U2 * (DT * DT))) / 2)))))
  -> (
 forall acq_vr_fresh_0000, ((((In BN acq_vr_fresh_0000) -> forall acq_srm_fresh_0000, ((((In BBOOL acq_srm_fresh_0000) -> forall acq_sfam_fresh_0000, ((((In BBOOL acq_sfam_fresh_0000) -> forall acq_sim_fresh_0000, ((((In BBOOL acq_sim_fresh_0000) -> forall acq_qr_fresh_0000, ((((In BN acq_qr_fresh_0000) -> forall acq_lrm_fresh_0000, ((((In BBOOL acq_lrm_fresh_0000) -> forall acq_lfam_fresh_0000, ((((In BBOOL acq_lfam_fresh_0000) -> forall acq_lim_fresh_0000, ((((In BBOOL acq_lim_fresh_0000) -> (In (total_function (interval 1 NB_PUMP) BBOOL ) ((interval 1 NB_PUMP) * {= false =})))))))))))))))))))))))))) ) )
 .
try intuition || red ;  red ; red ; omega.
Qed.
 