#!/bin/sh
#set -x
echo "haRVey certifying procedure started"

rm -fr .harvey-tmp BAF certify.run certify2.run
mkdir .harvey-tmp
mkdir BAF
touch certify.run

eprover --version > eprover.version
if (diff eprover.version Steinthal > /dev/null); then
  certificate=certify.Steinthal
  echo "using E Prover version 8 (Steinthal)"
else
  echo "cannot identify your version of eprover"
  echo "bailing out"
  echo "please install E Prover version 8 (Steinthal)"
  exit
fi

line="-------------------------------------------------------------------------------"
echo "- certifying rvc"
# output progression bar interval
for file in `ls -X suite/*.rv`
do echo -n "|"; done
echo ""
# test rvc
for file in `ls -X suite/*.rv`
do (prefix=`basename $file .rv`; ../rvc/rvc suite/$prefix.rv BAF/$prefix.baf; echo -n "."); done
echo ""
# test rv
echo "- certifying rv"
echo -n "||||" #
for file in `ls -X BAF/*.baf`
do echo -n "|"; done
echo ""
../rv/rv BAF/this-file-does-not-exist >> certify.run && echo -n "."
echo $line >> certify.run
../rv/rv --help >> certify.run && echo -n "."
echo $line >> certify.run
../rv/rv --usage >> certify.run && echo -n "."
echo $line >> certify.run
for file in `ls -X BAF/*.baf`
do (prefix=`basename $file .baf`; ../rv/rv --verbose=-2 --output-directory=.harvey-tmp --delete-files BAF/$prefix.baf >> certify.run && echo -n "."; echo $line >> certify.run); done

rm -fr .harvey-tmp

echo ""
if (diff certify.run $certificate); then
  echo "Your installation of haRVey is certified"
else
  echo "Your installation of haRVey has failed"
fi

