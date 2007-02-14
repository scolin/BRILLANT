MACHINE DB_Console
SEES Types
VARIABLES
  console_alarms, alarms_status
INVARIANT
  console_alarms <: AlarmIds
& alarms_status : console_alarms --> AlarmStatus
INITIALISATION
  console_alarms:={} || alarms_status := {} * {Inactive}
OPERATIONS

  reset_alarm(aid) =
  PRE 
    aid : console_alarms
  & alarms_status(aid) = Active
  THEN
    alarms_status := alarms_status <+ { aid |-> Inactive }
  END;

  active <-- get_active_alarms =
  BEGIN
    active := alarms_status~[{Active}]
  END

END