/*? **************************** DIGILOG ************************************
 * Date : @(#) sccs get 8/23/96
 *
 * File : Cycle_S_1.mch
 *
 * Version : 1.8
 *
 * Directory : /home/IPSN/ebt/DEMON/Control/spec/SCCS/s.Cycle_S_1.mch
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
 *			main_S
 *			read_va
 *			read_stk
 *			read_sok
 *
 *---------------------------------------------------------------------------
 *
 * Modifications :
 *
 ************************************************************************* ?*/

MACHINE
	Cycle_S_1


SEES
	Constants_L_1

VISIBLE_VARIABLES
	va1, va2, stk, sok

INVARIANT
	va1 : NAT & va2 : NAT & va1 <= va2 & va2 <= WMAX &
	stk : BOOL &
	sok : BOOL


INITIALISATION
	va1 := 0 ||
	va2 := WMAX ||
	stk :: BOOL ||
	sok :: BOOL

OPERATIONS
	main_S =
		ANY va1_l, va2_l 
		WHERE
			va1_l : NAT & va2_l : NAT & va1_l <= va2_l & va2_l <= WMAX
		THEN
			va1 := va1_l ||
			va2 := va2_l ||
			stk :: BOOL ||
			sok :: BOOL
		END;

	va1_a, va2_a <-- read_va =
		BEGIN
			va1_a := va1 ||
			va2_a := va2
		END;

	stk_a <-- read_stk =
		BEGIN
			stk_a := stk
		END;

	sok_a <-- read_sok =
		BEGIN
			sok_a := sok
		END
END

