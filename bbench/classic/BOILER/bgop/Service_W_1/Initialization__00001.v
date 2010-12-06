 

Require Import Blib.

Theorem op:
forall CAP DT M1 M2 N1 N2 NB_PUMP PNOMINAL PUMP1 PUMP2 PUMP3 PUMP4 U1 U2 WMAX acq_lfam acq_lim acq_lrm acq_pcl_0 acq_pop_0 acq_pr acq_qr acq_rfam acq_rim acq_rr acq_rrm acq_sfam acq_sim acq_srm acq_vr acq_wfam acq_wim acq_wpcl_0 acq_wpop_1 acq_wrm controller_number, ( 
 (In BN controller_number) -> 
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
(In BBOOL acq_lim) -> 
(In BBOOL acq_lfam) -> 
(In BBOOL acq_lrm) -> 
(In BN acq_qr) -> 
(In BBOOL acq_sim) -> 
(In BBOOL acq_sfam) -> 
(In BBOOL acq_srm) -> 
(In BN acq_vr) -> 
(In (total_function (interval 1 NB_PUMP) BBOOL ) acq_wim) -> 
(In (total_function (interval 1 NB_PUMP) BBOOL ) acq_wfam) -> 
(In (total_function (interval 1 NB_PUMP) BBOOL ) acq_wrm) -> 
(In (total_function (interval 1 NB_PUMP) BN ) acq_pr) -> 
(In {= 0, PNOMINAL =} (app acq_pr (1) _)) -> 
(In {= 0, PNOMINAL =} (app acq_pr (2) _)) -> 
(In {= 0, PNOMINAL =} (app acq_pr (3) _)) -> 
(In {= 0, PNOMINAL =} (app acq_pr (4) _)) -> 
(In (total_function (interval 1 NB_PUMP) BBOOL ) acq_rim) -> 
(In (total_function (interval 1 NB_PUMP) BBOOL ) acq_rfam) -> 
(In (total_function (interval 1 NB_PUMP) BBOOL ) acq_rrm) -> 
(In (total_function (interval 1 NB_PUMP) BBOOL ) acq_rr) -> 
(In BBOOL acq_pop_0) -> 
(In BBOOL acq_pcl_0) -> 
(In BBOOL acq_wpop_1) -> 
(In BBOOL acq_wpcl_0)
  -> (
 forall wtk_fresh_0000, ((((In BBOOL wtk_fresh_0000) -> forall wok_fresh_0000, ((((In BBOOL wok_fresh_0000) -> forall wram_fresh_0000, ((((In BBOOL wram_fresh_0000) -> forall wfm_fresh_0000, ((((In BBOOL wfm_fresh_0000) -> forall wfam_fresh_0000, ((((In BBOOL wfam_fresh_0000) -> forall wrm_fresh_0000, ((((In BBOOL wrm_fresh_0000) -> forall wim_fresh_0000, ((((In BBOOL wim_fresh_0000) -> forall unknown_state_fresh_0000, ((((In BBOOL unknown_state_fresh_0000) -> (In BBOOL unknown_state_fresh_0000))))))))))))))))))))))))) ) )
 .
try intuition || red ;  red ; red ; omega.
Qed.
 