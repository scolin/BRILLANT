#!/bin/sed -f 

/[ \t]*keywords[ \t]*=[ \t]*".*",/ {
  s/;[ \t]*\([^ ]\)/, \1/g
}

/[ \t]*keywords[ \t]*=[ \t]*".*",/ {
  s/[ ]*,[ ]*/, /g
}

