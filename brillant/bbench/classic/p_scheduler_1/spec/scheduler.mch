MACHINE

  scheduler

SETS

  PID

VARIABLES

  active, ready, waiting

INVARIANT

  active <: PID
& ready <: PID
& waiting <: PID
& ready /\ active = {}
& ready /\ waiting = {}
& active /\ waiting = {}
& card(active) <= 1

INITIALISATION

  active,ready := {},{} || waiting := PID

OPERATIONS

  oswap = 
    PRE active /= {}
    THEN
      waiting := waiting \/ active ||
      IF (ready /= {}) THEN
        ANY y1 WHERE y1 : ready
        THEN
          active := {y1} ||
          ready := ready \ {y1}
        END
      ELSE active := {} END
    END;

  oready(pw) = 
    PRE pw : waiting
    THEN
      waiting := waiting \ {pw} ||
      IF (active /= {}) THEN
        ready := ready \/ {pw}
      ELSE active := {pw} END
    END

END
