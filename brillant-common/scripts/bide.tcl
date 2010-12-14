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

set base "/users/estas/mariano/AB/"

set specdir "spec"

set gopdir "bgop"

set latexdir "tex"

set projects [glob -type {d r w}  -nocomplain -tail -directory $base *]







label .top  -text "Boulinette DashBoard" -relief raised -width 40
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
    bind .$b._$action <Button-1> "exec boulinette -C $base $action > test.log" 
}

set actions "P T G B X tX"

set call("P") "boulinette btyper"
set call("T") "boulinette btyper"
set call("G") "boulinette bgop "
set call("B") "boulinette bicoax"
set call("X") "boulinette check"
set call("tX") "boulinette latex"

set i 0



# foreach item  $mchs {
#     frame .$i -relief raised
#     # Component label
#     pack  .$i -side top 
#     button .$i.l -text $item -width 20 -anchor w
#     balloon .$i.l "edit with emacs $item"
#     pack .$i.l -side left 
#     bind .$i.l <Button-1> "exec emacs $item &" 

#     # Actions
#     foreach action $actions {
# 	label .$i._$action -text " $action " -relief groove
# 	balloon .$i._$action " $call("$action")"
# 	pack .$i._$action -fill x -side left
# 	bind .$i._$action <Button-1> "exec  $call("$action") $item" 
#     }
#     incr i
# }

#set model "$mchs $refs $imps"
#set bgopdirs [glob -nocomplain "$base/$gopdir/*/"]


listbox .lprojects -listvariable projects  -height 40 -width 20
pack .lprojects -side left

bind .lprojects <<ListboxSelect>> selection_projects
bind .lprojects <Double-Button-1> run_projects


proc selection_projects {} {
    puts "<<ListboxSelect>> .projects"
    foreach i [.lprojects curselection] { 
	puts [lindex $::projects $i] 
    }
}

proc run_projects {} {
    global model xmls texs bgopdirs base specdir project
    foreach i [.lprojects curselection] { 
	set project [lindex $::projects $i] 
	set model [glob -type f -nocomplain -tail -directory $base/$project/spec *.mch]
	puts $model
	set xmls [glob  -type f -nocomplain -tail -directory $base/$project/xml        *.xml]
	set texs [glob  -type f -nocomplain -tail -directory $base/$project/tex  *.tex]
	set bgopdirs [glob -type d -nocomplain -tail -directory $base/$project/bgop/ *]
    }
}


set mchs [glob -type f -nocomplain -tail -directory $base/$specdir *.mch]
set refs [glob -type f -nocomplain -tail -directory $base/$specdir *.ref]
set imps [glob -type f -nocomplain -tail -directory $base/$specdir *.imp]

set texs [glob -nocomplain "$base/$latexdir/*.tex"]


set colwidth 20

listbox .lb -listvariable model -selectmode extended -height 40 -width $colwidth
pack .lb -side left


bind .lb <<ListboxSelect>> selection_model
bind .lb <Double-Button-1> run_model


proc selection_model {} {
    puts "<<ListboxSelect>> .texs"
    foreach i [.lb curselection] { 
	puts [lindex $::model $i] 
    }
}

proc run_model {} {
    global base project
   foreach i [.lb curselection] { 
       set xmlfile "$base/$project/[lindex $::model $i]"
	exec xdg-open  $xmlfile &
    }
}


# Dealing with xml files

set xmls [glob -nocomplain "$base/xml/*.xml"]

listbox .lxmls -listvariable xmls -selectmode extended  -height 40 -width $colwidth
pack .lxmls -side left


bind .lxmls <<ListboxSelect>> selection_xmls
bind .lxmls <Double-Button-1> run_xmls

balloon .lxmls "<Return> to XML view"

proc selection_xmls {} {
    puts "<<ListboxSelect>> .xmls"
    foreach i [.lxmls curselection] { 
	puts [lindex $::xmls $i] 
    }
}

proc run_xmls {} {
    global base project
   foreach i [.lxmls curselection] { 
       set file "$base/$project/xml/[lindex $::xmls $i]"
	exec xdg-open  $file &
    }
}




# Dealing with LaTeX files (in $base/tex directory)

listbox .ltexs -listvariable texs -selectmode extended  -height 40 -width $colwidth
pack .ltexs -side left


bind .ltexs <<ListboxSelect>> selection_texs
bind .ltexs <Double-Button-1> run_texs

balloon .ltexs "<Return> to LaTeX edit"

proc selection_texs {} {
    puts "<<ListboxSelect>> .texs"
    foreach i [.ltexs curselection] { 
	puts [lindex $::texs $i] 
    }
}

proc run_texs {} {
    global base project
    foreach i [.ltexs curselection] { 
	set file "$base/$project/tex/[lindex $::texs $i]"
	exec xdg-open  $file &
    }
}



listbox .lbgopdirs -listvariable bgopdirs   -height 40 -width $colwidth
pack .lbgopdirs -side left

bind .lbgopdirs <Double-Button-1> run_bgopdirs



# Dealing with COQ files (in $base/bgop/<selected-dir>) directory)

listbox .lcoqs -listvariable coqs -selectmode extended  -height 40 -width $colwidth
pack .lcoqs -side left


bind .lcoqs <<ListboxSelect>> selection_coqs

bind .lcoqs <Return> run_coqs
bind .lcoqs <Double-Button-1> run_coqs

balloon .lcoqs "(<Return>/<Button-2>) to (multipe/single) edit"


proc selection_coqs {} {
    puts "<<ListboxSelect>> .coqs"
    foreach i [.lcoqs curselection] { 
	puts [lindex $::coqs $i] 
    }
}

proc run_coqs {} {
    global project base gopdir
 #   set files ""
    foreach i [.lcoqs curselection] { 
	set file $base/$project/bgop/$gopdir/[lindex $::coqs $i] 
#	set files "$files $file"
    }
    exec coqide -I /usr/share/brillant/bicoax/lib  $file &
}





proc run_bgopdirs {} {
    global coqs base project gopdir
    foreach i [.lbgopdirs curselection] { 
	set dir [lindex $::bgopdirs $i]
	set gopdir $dir
	set coqs [glob -nocomplain  -type f -nocomplain -tail -directory $base/$project/bgop/$dir *.v]
    }
}