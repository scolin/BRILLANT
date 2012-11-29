MACHINE        date_0_1
CONSTANTS      year, month, day
PROPERTIES     year  = NAT
             & month = 1..12
             & day   = 1..31
VARIABLES      une_date
INVARIANT      une_date : year * month * day
INITIALISATION une_date := (1990,13,40 )
END
