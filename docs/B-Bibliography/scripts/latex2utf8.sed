#!/bin/sed -f

# This script transforms LaTeX accents (macros) in their utf-8
# equivalent (edit this file with a unicode-aware editor !)

# Bugs: far from complete

s/{\\'[ \t]*a}/á/g
s/{\\`[ \t]*a}/à/g
s/{\\^[ \t]*a}/â/g
s/{\\~[ \t]*a}/ã/g

s/{\\'[ \t]*e}/é/g
s/{\\`[ \t]*e}/è/g
s/{\\^[ \t]*e}/ê/g
s/{\\~[ \t]*e}/ẽ/g

s/{\\'[ \t]*i}/í/g
s/{\\`[ \t]*i}/ì/g
s/{\\^[ \t]*i}/î/g
s/{\\~[ \t]*i}/ĩ/g

s/{\\'[ \t]*\\i}/í/g
s/{\\`[ \t]*\\i}/ì/g
s/{\\^[ \t]*\\i}/î/g
s/{\\~[ \t]*\\i}/ĩ/g

s/{\\'[ \t]*o}/ó/g
s/{\\`[ \t]*o}/ò/g
s/{\\^[ \t]*o}/ô/g
s/{\\~[ \t]*o}/õ/g

s/{\\'[ \t]*u}/ú/g
s/{\\`[ \t]*u}/ù/g
s/{\\^[ \t]*u}/û/g
s/{\\~[ \t]*u}/ũ/g

s/{\\c[ \t]*c}/ç/g

s/{\([a-zA-Z]\+\)}/\1/g
