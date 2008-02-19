#!/bin/sed -f

# This script escapes special characters so that bib2bib interprets them
# correctly (especially the single quote)

s/\\/\\\\/g
s/'/'\\''/g
