/*? **************************** DIGILOG ************************************
 * Date : @(#) sccs get 6/7/96
 *
 * File : Cycle_L_1.mch
 *
 * Version : 1.7
 *
 * Directory : /home/IPSN/ebt/DEMON/Control/spec/SCCS/s.Cycle_L_1.mch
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
 *			main_L
 *			read_qa
 *			read_qc
 *			read_eqs		
 *---------------------------------------------------------------------------
 *
 * Modifications :
 *
 ************************************************************************* ?*/

MACHINE
	Cycle_L_1

VISIBLE_VARIABLES
	qa1, qa2, qc1, qc2, eqs

INVARIANT
	qa1 : NAT &
	qa2 : NAT &
	qc1 : NAT &
	qc2 : NAT &
	eqs : BOOL

INITIALISATION
	qa1 :: NAT ||
	qa2 :: NAT ||
	qc1 :: NAT ||
	qc2 :: NAT ||
	eqs :: BOOL

OPERATIONS
	main_L =
		BEGIN
			qa1 :: NAT ||
			qa2 :: NAT ||
			qc1 :: NAT ||
			qc2 :: NAT ||
			eqs :: BOOL
		END;

	qa1_a, qa2_a <-- read_qa =
		BEGIN
			qa1_a := qa1 ||
			qa2_a := qa2
		END;

	qc1_a, qc2_a <-- read_qc =
		BEGIN
			qc1_a := qc1 ||
			qc2_a := qc2
		END;

	eqs_a <-- read_eqs =
		BEGIN
			eqs_a := eqs
		END
END





