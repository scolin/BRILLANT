/*? **************************** DIGILOG ************************************
 * Date : @(#) sccs get %G%
 *
 * File : %M%
 *
 * Version : %I%
 *
 * Directory : %P%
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
 * Fonctions :
 *			main_X
 *      read_pa_tot
 *      read_wtk_tot
 *      read_wok_tot
 *---------------------------------------------------------------------------
 *
 * Modifications :
 *
 ************************************************************************* ?*/

MACHINE
	Cycle_X_1

SEES
	Constants_L_1

VISIBLE_VARIABLES
	pa1_tot,
	pa2_tot,
	wtk_tot, 
	wok_tot

INVARIANT
	pa1_tot : NAT &
	pa2_tot : NAT &
	wtk_tot : BOOL &
	wok_tot : BOOL

INITIALISATION
	pa1_tot :: NAT ||
	pa2_tot :: NAT ||
	wtk_tot :: BOOL ||
	wok_tot :: BOOL

OPERATIONS

	main_X =
		BEGIN
			pa1_tot :: NAT ||
			pa2_tot :: NAT ||
			wtk_tot :: BOOL ||
			wok_tot :: BOOL
		END;

	pa1_tot_a, pa2_tot_a <-- read_pa_tot =
		BEGIN
			pa1_tot_a := pa1_tot ||
			pa2_tot_a := pa2_tot
		END;

	wtk_tot_a <-- read_wtk_tot =
		BEGIN
			wtk_tot_a := wtk_tot
		END;

	wok_tot_a <-- read_wok_tot =
		BEGIN
			wok_tot_a := wok_tot
		END
END

