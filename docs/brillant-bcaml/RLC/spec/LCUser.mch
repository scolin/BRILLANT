/* $Id: LCUser.mch,v 1.1 2006/03/20 13:51:27 gmariano Exp $ */
/* ----------------------------
 * Copyright (c) 2004 - INRETS
 * ----------------------------
 *  Project: 	RLC
 *  Created:	Wed Feb 11 11:32:21 2004
 *  Author: 	Rafael MARCANO
 */

MACHINE LCUser
    
SETS LCUSER
    
VARIABLES
    lcUser, isCrossing
    
INVARIANT
    lcUser <: LCUSER &
    isCrossing : lcUser --> BOOL
    
INITIALISATION
    lcUser,isCrossing := {},{}
    
OPERATIONS
    addLcUser(new) =
    PRE	new : LCUSER - lcUser THEN
	lcUser := lcUser \/ {new} ||
	isCrossing := isCrossing <+ {new|->FALSE}	
    END;
    
    supLcUser(obj) =
    PRE obj <: lcUser THEN
	lcUser := lcUser - obj ||
	isCrossing := obj <<| isCrossing
    END
    
END
