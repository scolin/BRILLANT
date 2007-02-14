MACHINE DB_Sensor
SEES Types
VARIABLES
  sensor_alarms
INVARIANT
  sensor_alarms <: AlarmIds
INITIALISATION
  sensor_alarms := {}
OPERATIONS

  nb <-- number_of_active_alarms =
  BEGIN
    nb := card(sensor_alarms)
  END;

  aid <-- new_alarm(type) =
  PRE
    type : AlarmTypes
  THEN
    ANY uid
    WHERE uid : AlarmIds - sensor_alarms
    THEN 
      aid := uid ||
      sensor_alarms := sensor_alarms \/ {uid}
    END
  END
END