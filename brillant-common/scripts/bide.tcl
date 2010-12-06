#!/usr/bin/wish -f


# Georges Mariano (georges.mariano@inrets.fr)

proc balloon {w help} {
    bind $w <Any-Enter> "after 500 [list balloon:show %W [list $help]]"
    bind $w <Any-Leave> "destroy %W.balloon"
}

proc balloon:show {w arg} {
    if {[eval winfo containing  [winfo pointerxy .]]!=$w} {return}
    set top $w.balloon
    catch {destroy $top}
    toplevel $top -bd 1 -bg black
    wm overrideredirect $top 1
#    if {[string equal [tk windowingsystem] aqua]}  {
#	::tk::unsupported::MacWindowStyle style $top help none
#    }
    pack [message $top.txt -aspect 10000 -bg lightyellow \
	      -font fixed -text $arg]
    set wmx [winfo rootx $w]
    set wmy [expr [winfo rooty $w]+[winfo height $w]]
    wm geometry $top \
      [winfo reqwidth $top.txt]x[winfo reqheight $top.txt]+$wmx+$wmy
    raise $top
}

# Example:
#button  .b -text Exit -command exit
#balloon .b "Push me if you're done with this"
#pack    .b


# Copyright 2010

set specdir "spec"

set gopdir "bgop"

set mchs [glob -nocomplain "$specdir/*.mch"]
set refs [glob -nocomplain "$specdir/*.ref"]
set imps [glob -nocomplain "$specdir/*.imp"]


puts $mchs

puts $refs

puts $imps





label .top  -text "Boulinette DashBoard" -relief raised 
pack .top -side top  


set b boulinette
frame .$b -relief raised
pack .$b -side left

#pack .$b.all -side left

set actions "all dirs parsing latex txt typing gop clean"
   

foreach action $actions {
    label .$b._$action -text $action -relief groove
    balloon .$b._$action "boulinette $action"
    pack .$b._$action -fill x -side top
    bind .$b._$action <Button-1> "exec boulinette $action > test.log" 
}

set actions "P T G B X tX"

set call("P") "boulinette btyper"
set call("T") "boulinette btyper"
set call("G") "boulinette bgop "
set call("B") "boulinette bicoax"
set call("X") "boulinette check"
set call("tX") "boulinette latex"

set i 0


foreach item  $mchs {
    frame .$i -relief raised
    # Component label
    pack  .$i -side top 
    button .$i.l -text $item -width 20 -anchor w
    balloon .$i.l "edit with emacs $item"
    pack .$i.l -side left 
    bind .$i.l <Button-1> "exec emacs $item &" 

    # Actions
    foreach action $actions {
	label .$i._$action -text " $action " -relief groove
	balloon .$i._$action " $call("$action")"
	pack .$i._$action -fill x -side left
	bind .$i._$action <Button-1> "exec  $call("$action") $item" 
    }
    incr i
}


foreach item  $refs {
    button .$i -text $item
    pack .$i 
#-fillx
    incr i
}

foreach item  $imps {
    button .$i -text $item
    pack .$i
    incr i
}



