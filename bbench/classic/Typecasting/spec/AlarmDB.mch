MACHINE AlarmDB
SEES Types
VARIABLES
  alarms, active_alarms
INVARIANT
  alarms <: AlarmIds
& active_alarms <: alarms 
INITIALISATION
  alarms := {}
|| active_alarms := {} 
OPERATIONS

  nb <-- number_of_active_alarms =
  BEGIN
    nb := card(active_alarms)
  END;

  active <-- get_active_alarms =
  BEGIN
    active := active_alarms
  END;

  reset_alarm(aid) =
  PRE aid : active_alarms
  THEN
    active_alarms := active_alarms - { aid } 
  END;

  aid <-- new_alarm(type) =
  PRE
    type : AlarmTypes
  THEN
    ANY uid
    WHERE uid : AlarmIds - alarms
    THEN 
      aid := uid
    || alarms := alarms \/ {uid}
    || active_alarms := active_alarms \/ {uid}
    END
  END

END
