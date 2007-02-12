/*? **************************** DIGILOG ************************************
 * Date : @(#) sccs get 6/7/96
 *
 * File : Cycle_A_1.mch
 *
 * Version : 1.7
 *
 * Directory : /home/IPSN/ebt/DEMON/Control/spec/SCCS/s.Cycle_A_1.mch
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
 *		main_A
 *---------------------------------------------------------------------------
 *
 * Modifications :
 *
 ************************************************************************* ?*/

MACHINE
	Cycle_A_1

VISIBLE_VARIABLES
	pop, pcl, bok

INVARIANT
	pop : BOOL &
	pcl : BOOL &
	bok : BOOL 

INITIALISATION
	pop :: BOOL ||
	pcl :: BOOL ||
	bok :: BOOL

OPERATIONS
	main_A =
		BEGIN
			pop :: BOOL ||
			pcl :: BOOL ||
			bok :: BOOL
		END
END

