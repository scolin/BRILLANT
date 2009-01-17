let _ = GtkMain.Main.init ()

open Bbatch

open Projects


let _ = 
  let bbatch_session = new Bbatch.bbatch_session "/home/scolin/work/projets/Brillant/TestB" in
    projects_window bbatch_session
  
