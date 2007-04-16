/*? **************************** DIGILOG ************************************
 * Date : @(#) sccs get %G%
 *
 * File : %M%
 *
 * Version : %I%
 *
 * DIrectory : %P%
 *
 * Type	:	MACHINE
 *
 * Object :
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
 *
 *---------------------------------------------------------------------------
 *
 * Modifications :
 *		Unused
 *
 ************************************************************************* ?*/

MACHINE
	Constants_SW_1

CONSTANTS
	WMAX, U1, U2, PNOMINAL, DT

PROPERTIES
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

	U1*DT*DT : NAT1 &
	U2*DT*DT : NAT1  &
	(4*PNOMINAL + (U2*DT*DT)/2) : NAT1

END

