/*? **************************** DIGILOG ************************************
 * Date : @(#) sccs get 8/23/96
 *
 * Filej : Service_X_1.mch
 *
 * Version : 1.7
 *
 * Directory : /home/IPSN/ebt/DEMON/Control/spec/SCCS/s.Service_X_1.mch
 *
 * Type	:	MACHINE
 *
 * Object : Service which realize the controllers's synthesis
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
 *		synthesis_water
 *---------------------------------------------------------------------------
 *
 * Modifications :
 *
 ************************************************************************* ?*/

MACHINE
	Service_X_1

SEES
	Constants_L_1,
	W1.Cycle_W_1,
	W2.Cycle_W_1,
	W3.Cycle_W_1,
	W4.Cycle_W_1

VISIBLE_VARIABLES
	pa1_tot,
	pa2_tot,
	wtk_tot,
	wok_tot

INVARIANT
	pa1_tot : NAT & pa2_tot : NAT &
	pa1_tot <= pa2_tot & pa2_tot <= 4*PNOMINAL &
	wtk_tot : BOOL &
	wok_tot : BOOL
	

INITIALISATION
	pa1_tot := 0 ||
	pa2_tot := 0 ||
	wtk_tot :: BOOL ||
	wok_tot :: BOOL

OPERATIONS

	synthesis_water =
		BEGIN
			pa1_tot := (W1.pa1 + W2.pa1 + W3.pa1 + W4.pa1) || 
			pa2_tot := (W1.pa2 + W2.pa2 + W3.pa2 + W4.pa2) || 
			wtk_tot := bool(W1.wtk = TRUE & W2.wtk = TRUE & 
						W3.wtk = TRUE & W4.wtk = TRUE) ||
			wok_tot := bool(W1.wok = TRUE or W2.wok = TRUE or 
						W3.wok = TRUE or W4.wok = TRUE)
		END
END

