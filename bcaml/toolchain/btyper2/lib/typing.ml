open Project

let type_check project =
  let rootid = Project.get_project_id project in
  let rootimchcont=Project.find project rootid in
    (snd rootimchcont).machine
