
MACHINE
    RESERVATION(nb_max)
CONSTRAINTS
    nb_max : 1..1000
DEFINITIONS
    PLACES == (1..nb_max)
VARIABLES
    occupied
INVARIANT
    occupied : FIN(PLACES)
INITIALISATION
    occupied := {}
OPERATIONS
    nb <-- free_place =
    BEGIN
        nb := nb_max-card(occupied)
    END;

    places <-- reservation =
    PRE nb_max - card(occupied) /= 0
    THEN
        ANY pp WHERE
            pp : PLACES - occupied
        THEN
            places,occupied := pp,occupied\/{pp}
        END
    END;

    free(place) =
    PRE
        place: PLACES & place : occupied
    THEN
        occupied := occupied - {place}
        END

END

