/*? **************************** DIGILOG ************************************
 * Date : @(#) sccs get 8/23/96
 *
 * File : Constants_L_1.mch
 *
 * Version : 1.8
 *
 * Directory : /home/IPSN/ebt/DEMON/Control/spec/SCCS/s.Constants_L_1.mch
 *
 * Type	:	MACHINE
 *
 * Object : Contain all the constants use in the software. These constants
 *			are linked with porterties to guaranty the coherence of the
 *			chosen equipments.
 *			
 *
 * Copyright : (C) 1996 Jean-Raymond ABRIAL / DIGILOG - STERIA Mediterranee
 *
 *   Permission is granted to make and distribute verbatim copies of
 *   this file provided the copyright notice and this permission notice
 *   are preserved on all copies.
 *
 *   Permission is granted to copy and distribute modified versions of
 *   this file under the conditions for verbatim copying, provided also
 *   that the entire resulting derived work is distributed under the terms
 *   of a permission notice identical to this one.
 *
 *   Permission is granted to copy and distribute translations of this
 *   manual into another language, under the above conditions for modified
 *   versions
 *
 *	 This program is distributed in the hope that it will be useful,
 *   but WITHOUT ANY WARRANTY; without even the implied warranty of
 *   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.
 *
 *   This program can be redistributed or modified under the terms of
 *   the GNU General Public License. The General Public License can be
 *	 found in the file COPYING tha accompanies the source code.
 *
 *---------------------------------------------------------------------------
 *
 * Functions :
 *	 	none
 *---------------------------------------------------------------------------
 *
 * Modifications :
 *
 ************************************************************************* ?*/

MACHINE
	Constants_L_1

CONSTANTS
	N1, N2, M1, M2, CAP,
	PUMP1, PUMP2, PUMP3, PUMP4,
	NB_PUMP,
	WMAX, U1, U2, PNOMINAL, DT

PROPERTIES
	N1 : NAT1 & N2 : NAT1 &
	M1 : NAT1 & M2 : NAT1 &
	CAP : NAT1 &
	N1 < N2 &
	M1 < M2 &
	M1 < N1 &
	N2 < M2 &
	M2 < CAP &
	NB_PUMP : NAT &
	NB_PUMP = 4 &
	PUMP1 : NAT &
	PUMP2 : NAT &
	PUMP3 : NAT &
	PUMP4 : NAT &
	PUMP1 = 1 &
	PUMP2 = 2 &
	PUMP3 = 3 &
	PUMP4 = 4 &
	PUMP1 : 1..NB_PUMP &
	PUMP2 : 1..NB_PUMP &
	PUMP3 : 1..NB_PUMP &
	PUMP4 : 1..NB_PUMP &

    WMAX : NAT1 &
    U1 : NAT1 &
    U2 : NAT1 &
    DT : NAT1 &
    PNOMINAL : NAT1 &
    (PNOMINAL+PNOMINAL+PNOMINAL+PNOMINAL) : NAT1 &
    ((PNOMINAL+PNOMINAL+PNOMINAL+PNOMINAL)*DT) : NAT1 &
    U2*DT : NAT1 &
    U1*DT : NAT1 &
    U1*DT + WMAX : NAT1 &
    U2*DT <= WMAX &
    2*WMAX : NAT1 &
    WMAX*DT : NAT1 &
 
    (U1*DT*DT) : NAT1 &
    (U2*DT*DT) : NAT1 &
    (U1*DT*DT+1) : NAT1 &
    (U2*DT*DT+1) : NAT1 &
    (U2*DT*DT) : NAT1  &
    ((U1*DT*DT+1)/2) : NAT1 &
    ((U2*DT*DT+1)/2) : NAT1  &
    (4*PNOMINAL + (1+(U2*DT*DT))/2) : NAT1 &

	(CAP + 4*PNOMINAL*DT + (1+(U2*DT*DT))/2) : NAT1&
	(1+(U2*DT*DT))/2 - WMAX*DT : INT &
	CAP  + 4*PNOMINAL*DT : NAT1 &
	-(WMAX*DT + (1+(U2*DT*DT))/2) : INT
	
END

