/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Modelizes a date
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/

MACHINE
        Date

SEES
        Horloge

ABSTRACT_VARIABLES
        date

INVARIANT
        date : DATE

INITIALISATION
        date :: DATE

OPERATIONS

 /*?
  * set up of the date variable
  ?*/
actualiser_date =
        BEGIN
                date :: DATE
        END
;
 /*?
  * read operation
  ?*/
dte <-- date_courante =
        BEGIN
                dte := date
        END

END
