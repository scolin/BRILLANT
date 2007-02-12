/*? **************************** DIGILOG ************************************
 * Date : @(#) sccs get 6/7/96
 *
 * File : Service_S_1.mch
 *
 * Version : 1.7
 *
 * Directory : /home/IPSN/ebt/DEMON/Control/spec/SCCS/s.Service_S_1.mch
 *
 * Type	:	MACHINE
 *
 * Object : Service concerning the steam level instrument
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
 *		read_steam
 * 		steam_test
 *		adjust_steam
 *		calculate_current_steam
 *---------------------------------------------------------------------------
 *
 * Modifications :
 *
 ************************************************************************* ?*/

MACHINE
	Service_S_1

SEES
	Constants_L_1, Acq_1

VISIBLE_VARIABLES
	sim,
	srm,
	sfam,
	vr,
	va1,
	va2,
	vc1,
	vc2,
	sfm,
	sram,
	sok,
	stk

INVARIANT
	sim : BOOL & srm : BOOL & sfam : BOOL & vr : NAT &
	va1 : NAT & va2 : NAT & va1 <= va2 & va2 <= WMAX &
	vc1 : NAT & vc2 : NAT & vc1 <= vc2 & vc2 <= WMAX &
	sfm : BOOL & sram : BOOL & sok : BOOL & stk : BOOL

INITIALISATION
	sim :: BOOL ||
	srm :: BOOL ||
	sfam :: BOOL ||
	vr :: NAT ||
	va1 := 0 ||
	va2 := WMAX ||
	vc1 := 0 ||
	vc2 := WMAX ||
	sfm :: BOOL ||
	sram :: BOOL ||
	sok :: BOOL ||
	stk :: BOOL

OPERATIONS
	read_steam =
		BEGIN
			sim := acq_sim ||
			srm := acq_srm ||
			sfam := acq_sfam ||
			vr := acq_vr
		END;

	steam_test = 
		BEGIN
			stk := bool (sim = TRUE & vr <= WMAX & 
						 (sok = FALSE  or srm = FALSE) &
						 (sfam = FALSE or sfm = TRUE)) ||

			sfm := bool (((vr /:vc1..vc2) &
						 (sok = TRUE or srm = TRUE)) or
						 (sfm = TRUE & sfam = TRUE)) ||

			sok := bool ((vr : vc1..vc2) &
						 (sok = TRUE or srm = TRUE)) ||

			sram := srm 
		END;


	adjust_steam =
		IF (sok = TRUE) THEN
			va1 := min({vr, WMAX}) ||
			va2 := min({vr, WMAX})
		ELSE
			va1 := vc1 ||
			va2 := vc2
		END;

	calculate_current_steam =
		LET xx,yy BE
			xx = va1 - (U2*DT) &
			yy = va2 + (U1*DT) /* &
			xx : INT &
			yy : NAT  */
		IN
			vc1 := min({WMAX, max({xx, 0})}) ||
			vc2 := min({WMAX, max({yy, 0})})
		END
END

