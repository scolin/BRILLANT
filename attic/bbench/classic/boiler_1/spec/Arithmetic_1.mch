/*? **************************** DIGILOG ************************************
 * Date : @(#) sccs get 6/7/96
 *
 * File : Arithmetic_1.mch
 *
 * Version : 1.4
 *
 * Directory : /home/IPSN/ebt/DEMON/Control/spec/SCCS/s.Arithmetic_1.mch
 *
 * Type	:	MACHINE
 *
 * Object : Implementation of arithmetic functions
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
 *
 *   This program can be redistributed or modified under the terms of
 *   the GNU General Public License. The General Public License can be
 *	 found in the file COPYING tha accompanies the source code.
 *
 *
 *--------------------------------------------------------------------------- *
 * Functions :
 *		ReturnMinimum
 *		ReturnMaximum
 *---------------------------------------------------------------------------
 *
 * Modifications :
 *
 ************************************************************************* ?*/
MACHINE
	Arithmetic_1

OPERATIONS
	
	min_a <-- ReturnMinimum(xx,yy) =
		PRE
			xx : INT  & yy : INT
		THEN
			min_a := min({xx,yy})
		END;

	max_a <-- ReturnMaximum(xx,yy) =
		PRE
			xx : INT  & yy : INT
		THEN
			max_a := max({xx,yy})
		END
END
