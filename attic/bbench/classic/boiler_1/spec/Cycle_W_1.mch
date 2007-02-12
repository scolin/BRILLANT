/*? **************************** DIGILOG ************************************
 * Date : @(#) sccs get 6/7/96
 *
 * File : Cycle_W_1.mch
 *
 * Version : 1.7
 *
 * Directory : /home/IPSN/ebt/DEMON/Control/spec/SCCS/s.Cycle_W_1.mch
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
 *		main_W
 *		read_pa
 *		read_wtk
 *		read_wok
 *---------------------------------------------------------------------------
 *
 * Modifications :
 *
 ************************************************************************* ?*/

MACHINE
	Cycle_W_1 (controller_number)

CONSTRAINTS
	controller_number : NAT

SEES
	Constants_L_1

VISIBLE_VARIABLES
	pa1, pa2, wtk, wok

INVARIANT
	pa1 : {0, PNOMINAL} &
	pa2 : {0, PNOMINAL} &
    pa1<= pa2 &
	wtk : BOOL &
	wok : BOOL

INITIALISATION
	pa1 := 0 ||
	pa2 := PNOMINAL ||
	wtk :: BOOL ||
	wok :: BOOL


OPERATIONS
	main_W =
		PRE
			controller_number : 1..NB_PUMP
		THEN
			pa1, pa2 : (pa1 : {0, PNOMINAL} &
						pa2 : {0, PNOMINAL} &
						pa1 <= pa2) ||
			wtk :: BOOL ||
			wok :: BOOL
		END;

	pa1_a, pa2_a <-- read_pa =
		BEGIN
			pa1_a := pa1 ||
			pa2_a := pa2
		END;

	wtk_a <-- read_wtk =
		BEGIN
			wtk_a := wtk
		END;

	wok_a <-- read_wok =
		BEGIN
			wok_a := wok
		END
END

